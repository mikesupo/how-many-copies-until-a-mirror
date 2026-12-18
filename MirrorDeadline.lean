import Std

/- S.A.I.L. | preprint v1.0 | Michael S. Moniz
   A family with first occurrences (k,k,k).
   Uses only Lean 4.19.0 Std. An integer argument on arbitrary
   permutations of the actual doubled multiset. -/
namespace Waiting

def Z (k : Nat) : Int := 2*(k:Int)+1
def Y (k : Nat) : Int := Z k + 2
def base (k m : Nat) : List Int := List.replicate m 2 ++ List.replicate (k-1) (Y k)
def walls (k m t : Nat) : List Int := base k m ++ List.replicate t (Z k)

/-- End state s is specified separately. Every internal state is positive. -/
def Route (r : Int) : List Int → Int → Prop
  | [], s => r = s
  | a::xs, s => (xs ≠ [] → r < a) ∧ Route (a-r) xs s

def Free (L : List Int) : Prop :=
  ∃ W : List Int, W.Perm (L++L) ∧ Route 0 W 0

/-- Positive one-copy order. -/
def One (L : List Int) : Prop :=
  ∃ W : List Int, W.Perm L ∧ ∃ f : Int, 0 < f ∧ Route 0 W f

private def Allowed (k : Nat) (x : Int) := x=2 ∨ x=Y k ∨ x=Z k
private def Budget (k w : Nat) (r : Int) :=
  ∃ p e : Int, r-1=p*Z k+2*e ∧ -(w:Int) ≤ e ∧ e ≤ w

private theorem start (k : Nat) : Budget k 0 1 := by
  exact ⟨0,0,by simp,by simp,by simp⟩

private theorem step {k w : Nat} {r a : Int} (b : Budget k w r)
    (ha : Allowed k a) :
    Budget k (w + if (a == Z k) = true then 1 else 0) (a-r) := by
  obtain ⟨p,e,h,l,u⟩ := b
  rcases ha with h1|h1|h1 <;> subst a
  · refine ⟨-p,-e,?_,?_,?_⟩
    · rw [Int.neg_mul]; omega
    · split <;> omega
    · split <;> omega
  · refine ⟨1-p,-e,?_,?_,?_⟩
    · rw [Int.sub_mul,Int.one_mul]; unfold Y; omega
    · split <;> omega
    · split <;> omega
  · simp only [beq_self_eq_true,if_true]
    refine ⟨1-p,-e-1,?_,by omega,by omega⟩
    rw [Int.sub_mul,Int.one_mul]
    omega

private theorem finish {k w : Nat} (h : Budget k w 0) : k ≤ w := by
  obtain ⟨p,e,g,l,u⟩ := h
  have hz : 0 ≤ Z k := by unfold Z; omega
  have hZ : Z k = 2*(k:Int)+1 := rfl
  by_cases hp : p=0
  · subst p; simp only [Int.zero_mul] at g; omega
  by_cases hpos : 0 < p
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) hz
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show p ≤ -1 by omega) hz
    omega

private theorem carry {k w : Nat} {r s : Int} {L : List Int}
    (h : Route r L s) (ok : ∀ x ∈ L, Allowed k x) (b : Budget k w r) :
    Budget k (w+L.count (Z k)) s := by
  induction L generalizing r w with
  | nil => change r=s at h; subst r; simpa using b
  | cons a L ih =>
    have t := ih h.2 (fun x hx => ok x (by simp [hx])) (step b (ok a (by simp)))
    rw [List.count_cons]
    rwa [Nat.add_right_comm, Nat.add_assoc] at t

/- At an internal 2 both adjacent residuals equal 1. Both sides
   therefore have their own budget for reaching zero. -/
private theorem splitCost {k : Nat} {r : Int} {L : List Int}
    (h : Route r L 0) (ok : ∀ x ∈ L, Allowed k x)
    (hm : 2 ≤ L.count 2) (init : 0 < r ∨ 3 ≤ L.count 2) :
    ∃ w : Nat, Budget k w r ∧ w+k ≤ L.count (Z k) := by
  induction L generalizing r with
  | nil => simp at hm
  | cons a L ih =>
    have hn : L ≠ [] := by
      intro e; subst L; have := List.count_le_length (a:=2) (l:=[a]); simp only [List.length_cons,List.length_nil] at this; omega
    have hr := h.1 hn
    have tail : ∀ x ∈ L, Allowed k x := fun x u => ok x (by simp [u])
    by_cases hs : a=2 ∧ 0<r
    · obtain ⟨e,pr⟩ := hs
      subst a
      have rr : r=1 := by omega
      subst r
      have rest : Route 1 L 0 := h.2
      have num := finish (carry rest tail (start k))
      exact ⟨0,start k,by rw [List.count_cons]; omega⟩
    · have enough : 2 ≤ L.count 2 := by
        rw [List.count_cons] at hm init
        simp only [beq_iff_eq] at hm init
        by_cases e : a=2
        · rw [if_pos e] at init; omega
        · rw [if_neg e] at hm; omega
      obtain ⟨w,b,lim⟩ := ih h.2 tail enough (Or.inl (by omega))
      have u := step b (ok a (by simp))
      rw [show a-(a-r)=r by omega] at u
      exact ⟨_,u,by rw [List.count_cons]; omega⟩

theorem freeLower (k m t : Nat) (hm2 : 2 ≤ m) (good : Free (walls k m t)) : k ≤ t := by
  obtain ⟨W,p,h⟩ := good
  have ok : ∀ x ∈ W, Allowed k x := by
    intro x hx
    have e := p.mem_iff.mp hx
    simp only [walls,base,List.mem_append,List.mem_cons,List.not_mem_nil,
      List.mem_replicate] at e
    unfold Allowed
    simp only [or_self,or_false] at e
    rcases e with ((⟨_,e⟩|⟨_,e⟩)|⟨_,e⟩)
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  have z2 : Z k ≠ 2 := by unfold Z; omega
  have y2 : Y k ≠ 2 := by unfold Y Z; omega
  have yz : Y k ≠ Z k := by unfold Y; omega
  have hm : W.count 2 = m+m := by
    rw [p.count_eq]
    simp [walls,base,List.count_append,List.count_replicate,beq_iff_eq,z2,y2]
  have hz : W.count (Z k) = t+t := by
    rw [p.count_eq]
    simp [walls,base,List.count_append,List.count_replicate,beq_iff_eq,Ne.symm z2,yz]
  obtain ⟨w,b,l⟩ := splitCost h ok (by omega) (Or.inr (by omega))
  have := finish b
  omega

private def segment (k : Nat) : Nat → List Int
  | 0 => [Z k,2]
  | j+1 => Z k :: Y k :: segment k j

private theorem segCount (k j : Nat) (a : Int) :
    (segment k j).count a =
      (if Z k = a then j+1 else 0) + (if Y k = a then j else 0) +
      (if 2 = a then 1 else 0) := by
  induction j with
  | zero => simp [segment,List.count_cons,beq_iff_eq]; omega
  | succ j ih =>
    simp only [segment,List.count_cons,beq_iff_eq,ih]
    repeat' split
    all_goals omega

private theorem segPath (k j : Nat) (r : Int) (pr : 0<r) (h : r+2*(j:Int)=2*(k:Int)) :
    Route r (segment k j) 1 := by
  induction j generalizing r with
  | zero =>
    simp [segment,Route,Z]
    omega
  | succ j ih =>
    simp only [segment,Route]
    exact ⟨fun _ => by unfold Z; omega,
      fun _ => by unfold Y Z; omega,
      ih (Y k-(Z k-r)) (by unfold Y Z; omega) (by unfold Y Z; omega)⟩

private theorem extend (W T : List Int) (r s u : Int)
    (h : Route r W s) (hs : 0 < s) (g : Route s T u) : Route r (W++T) u := by
  induction W generalizing r with
  | nil => change r=s at h; subst r; exact g
  | cons a W ih =>
    refine ⟨?_,ih _ h.2⟩
    intro _
    by_cases e : W=[]
    · subst W
      have q : a-r=s := h.2
      omega
    · exact h.1 e

private theorem more (z r : Int) (n : Nat) (hr : 0 < r) (hz : r < z) :
    ∃ f, 0 < f ∧ Route r (List.replicate n z) f := by
  induction n generalizing r with
  | zero => exact ⟨r,hr,rfl⟩
  | succ n ih =>
    obtain ⟨f,h,p⟩ := ih (z-r) (by omega) (by omega)
    rw [List.replicate_succ]
    exact ⟨f,h,fun _ => hz,p⟩

theorem oneUpper (k m t : Nat) (hm2 : 2 ≤ m) (hk : 0 < k) (ht : k ≤ t) : One (walls k m t) := by
  have hp : Route 0 (2::segment k (k-1)) 1 :=
    ⟨fun _ => by decide, segPath k (k-1) (2-0) (by decide) (by omega)⟩
  obtain ⟨f,h,q⟩ := more (Z k) 1 (t-k) (by decide) (by unfold Z; omega)
  have pad : ∀ a : Nat, Route 1 (List.replicate a 2) 1 := by
    intro a
    induction a with
    | zero => exact rfl
    | succ a ih =>
      rw [List.replicate_succ]
      exact ⟨fun _ => by decide, ih⟩
  refine ⟨(2::segment k (k-1))++List.replicate (m-2) 2++List.replicate (t-k) (Z k),?_,f,h,
    extend _ _ _ 1 f (extend _ _ _ 1 1 hp (by decide) (pad (m-2))) (by decide) q⟩
  apply List.perm_iff_count.mpr
  intro a
  simp only [walls,base,List.count_append,List.count_cons,segCount,
             List.count_replicate,List.count_nil,beq_iff_eq]
  repeat' split
  all_goals omega

theorem baseLength (k m : Nat) : (base k m).length = m+(k-1) := by
  simp [base]


/-- The first list supplies odd positions, the second even positions.
    In Interlace the two lists have equal length. -/
def weave (A B : List Int) : List Int :=
  match A with
  | [] => B
  | x::xs => x::weave B xs
termination_by A.length+B.length
decreasing_by simp; omega

def Interlace (L : List Int) : Prop :=
  ∃ A B : List Int, A.Perm L ∧ B.Perm L ∧ Route 0 (weave A B) 0

private theorem weavePerm (A B : List Int) : (weave A B).Perm (A++B) := by
  cases A with
  | nil => simp [weave]
  | cons x xs =>
    rw [weave,List.cons_append]
    exact ((weavePerm B xs).trans List.perm_append_comm).cons x
termination_by A.length+B.length
decreasing_by simp; omega

private theorem weaveEnd (A B : List Int) (x : Int) (h : A.length=B.length) :
    weave (A++[x]) B = weave A B ++ [x] := by
  induction A generalizing B with
  | nil =>
    have : B=[] := List.length_eq_zero_iff.mp h.symm
    subst B; simp [weave]
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.cons_append,weave,ih B h]

private theorem reflectRows (W : List Int) :
    ∃ A B : List Int, A.Perm W ∧ B.Perm W ∧ weave A B = W ++ W.reverse := by
  induction W with
  | nil => exact ⟨[],[],List.Perm.refl _,List.Perm.refl _,by simp [weave]⟩
  | cons x W ih =>
    obtain ⟨A,B,p,q,e⟩ := ih
    refine ⟨x::B,A++[x],q.cons x,?_,?_⟩
    · exact (List.perm_append_comm.trans (p.cons x))
    · rw [weave, weaveEnd A B x (p.length_eq.trans q.length_eq.symm),e]
      simp

private theorem reflectRoute (W : List Int) (r s : Int)
    (h : Route r W s) (g : 0<s) : Route r (W++W.reverse) r := by
  induction W generalizing r with
  | nil => exact rfl
  | cons a W ih =>
    have stepPos : r<a := by
      by_cases e : W=[]
      · subst W; have : a-r=s := h.2; omega
      · exact h.1 e
    rw [List.reverse_cons, List.cons_append, ← List.append_assoc]
    refine ⟨fun _ => stepPos,extend _ _ _ (a-r) r (ih _ h.2) (by omega) ?_⟩
    exact ⟨by simp,by change a-(a-r)=r; omega⟩

theorem oneToInterlace {L : List Int} (h : One L) : Interlace L := by
  obtain ⟨W,p,f,hf,hw⟩ := h
  obtain ⟨A,B,q,u,e⟩ := reflectRows W
  exact ⟨A,B,q.trans p,u.trans p,by rw [e]; exact reflectRoute W 0 f hw hf⟩

theorem interlaceToFree {L : List Int} (h : Interlace L) : Free L := by
  obtain ⟨A,B,p,q,e⟩ := h
  exact ⟨weave A B,(weavePerm A B).trans (p.append q),e⟩

theorem sharpFamily (k m t : Nat) (hk : 0<k) (hm2 : 2 ≤ m) :
    (base k m).length=m+(k-1) ∧
    (Free (walls k m t) ↔ k ≤ t) ∧
    (Interlace (walls k m t) ↔ k ≤ t) ∧
    (One (walls k m t) ↔ k ≤ t) := by
  exact ⟨baseLength k m,
    ⟨freeLower k m t hm2, fun e => interlaceToFree (oneToInterlace (oneUpper k m t hm2 hk e))⟩,
    ⟨fun e => freeLower k m t hm2 (interlaceToFree e), fun e => oneToInterlace (oneUpper k m t hm2 hk e)⟩,
    ⟨fun e => freeLower k m t hm2 (interlaceToFree (oneToInterlace e)), oneUpper k m t hm2 hk⟩⟩

#print axioms sharpFamily

end Waiting

/- A mirror at some t gives one by the bound.
-/
namespace Waiting

private theorem countTwo (W : List Int) (a b : Int) (ne : a ≠ b) :
    W.count a + W.count b ≤ W.length := by
  induction W with
  | nil => simp
  | cons x W ih =>
    simp only [List.count_cons,beq_iff_eq,List.length_cons]
    repeat' split
    all_goals omega

private theorem fill (P L : List Int) (le : ∀ x, P.count x ≤ L.count x) :
    ∃ T, (P++T).Perm L := by
  induction P generalizing L with
  | nil => exact ⟨L,List.Perm.refl L⟩
  | cons a P ih =>
    have mem : a ∈ L := List.count_pos_iff.mp (by
      have := le a; rw [List.count_cons_self] at this; omega)
    have h := List.perm_cons_erase mem
    have small : ∀ x, P.count x ≤ (L.erase a).count x := by
      intro x
      have l := le x
      rw [h.count_eq x,List.count_cons,List.count_cons] at l
      omega
    obtain ⟨T,p⟩ := ih _ small
    exact ⟨T,(p.cons a).trans h.symm⟩

private theorem finishSorted (T : List Int) (r : Int)
    (low : ∀ x ∈ T, r < x) (pos : 0 < r) :
    ∃ S f, S.Perm T ∧ Route r S f ∧ 0 < f := by
  let le : Int → Int → Bool := fun a b => decide (a ≤ b)
  have perm := List.mergeSort_perm T le
  have sorted : (T.mergeSort le).Pairwise (· ≤ ·) := by
    have u := List.sorted_mergeSort (le:=le)
      (by simp [le]; intros; omega) (by simp [le]; intros; omega) T
    simpa [le] using u
  have sub : ∀ (L : List Int) (s : Int), L.Pairwise (· ≤ ·) →
      (∀ x ∈ L, s < x) → 0 < s → ∃ f, Route s L f ∧ 0 < f := by
    intro L
    induction L with
    | nil => exact fun s _ _ p => ⟨s,rfl,p⟩
    | cons a L ih =>
      intro s ord hl hs
      obtain ⟨u,v⟩ := List.pairwise_cons.mp ord
      have ha := hl a (by simp)
      obtain ⟨f,g,p⟩ := ih (a-s) v (fun x hx => by have := u x hx; omega) (by omega)
      exact ⟨f,⟨fun _ => ha,g⟩,p⟩
  obtain ⟨f,p,h⟩ := sub _ r sorted (fun x hx => low x (perm.mem_iff.mp hx)) pos
  exact ⟨_,f,perm,p,h⟩

/- Read to the next d and remove adjacent z,z. The extra slot can be
   used only if the retained prefix starts with z. -/
private theorem capRun (W : List Int) (d z r f : Int)
    (ne : d ≠ z) (has : d ∈ W) (startOk : 0 < r ∨ W.head? ≠ some d)
    (path : Route r W f) (hf : 0 < f) :
    ∃ P h, P.Sublist W ∧ Route r P h ∧ 0 < h ∧ h < d ∧
      P.count z + W.count d + W.count z ≤
        W.length + (if P.head? = some z then 1 else 0) := by
  induction W generalizing r with
  | nil => simp at has
  | cons a W ih =>
    by_cases ad : a=d
    · subst a
      have pos : 0<r := by simpa using startOk
      have small : r<d := by
        by_cases e : W=[]
        · subst W; have : d-r=f := path.2; omega
        · exact path.1 e
      exact ⟨[],r,List.nil_sublist _,rfl,pos,small,by simpa using countTwo (d::W) d z ne⟩
    have tail : d ∈ W := (List.mem_cons.mp has).resolve_left (Ne.symm ad)
    have pr := path.1 (by intro e; rw [e] at tail; simp at tail)
    obtain ⟨P,h,sub,hp,ph,hd,lim⟩ := ih (a-r) tail (Or.inl (by omega)) path.2
    by_cases az : a=z
    · subst a
      by_cases e : P.head? = some z
      · cases P with
        | nil => simp at e
        | cons b Q =>
          have bz : b=z := by simpa using e
          subst b
          have hq : Route r Q h := by
            have g : Route (z-(z-r)) Q h := hp.2
            rw [show z-(z-r)=r by omega] at g
            exact g
          refine ⟨Q,h,((List.Sublist.cons z (List.Sublist.refl Q)).trans sub).cons z,hq,ph,hd,?_⟩
          simp only [List.count_cons_self,List.count_cons_of_ne ad,List.length_cons] at lim ⊢
          split at lim <;> split <;> omega
      · refine ⟨z::P,h,sub.cons₂ z,⟨fun _ => pr,hp⟩,ph,hd,?_⟩
        rw [if_neg e] at lim
        simp only [List.head?_cons,if_true,List.count_cons_self,List.count_cons_of_ne ad,List.length_cons]
        omega
    · refine ⟨a::P,h,sub.cons₂ a,⟨fun _ => pr,hp⟩,ph,hd,?_⟩
      simp only [List.count_cons_of_ne ad,List.count_cons_of_ne az,List.length_cons]
      split at lim <;> split <;> omega

private theorem capPrefix (W : List Int) (d z f : Int)
    (hd : 0<d) (ne : d ≠ z) (mult : 2 ≤ W.count d)
    (path : Route 0 W f) (hf : 0 < f) :
    ∃ P h, P.Sublist W ∧ Route 0 P h ∧ 0 < h ∧ h < d ∧
      P.count z + W.count d + W.count z ≤ W.length + 1 := by
  by_cases a : W.head? = some d
  · cases W with
    | nil => simp at a
    | cons x W =>
      have e : x=d := by simpa using a
      subst x
      rw [List.count_cons_self] at mult
      have p : Route d W f := by simpa using (show Route (d-0) W f from path.2)
      obtain ⟨P,h,s,r,v,b,j⟩ :=
        capRun W d z d f ne (List.count_pos_iff.mp (by omega)) (Or.inl hd) p hf
      refine ⟨d::P,h,s.cons₂ d,⟨fun _ => hd,by simpa using r⟩,v,b,?_⟩
      simp only [List.count_cons_of_ne ne,List.count_cons_self,List.length_cons]
      split at j <;> omega
  · obtain ⟨P,h,s,r,v,b,j⟩ :=
      capRun W d z 0 f ne (List.count_pos_iff.mp (by omega)) (Or.inr a) path hf
    exact ⟨P,h,s,r,v,b,by split at j <;> omega⟩

def added (B : List Int) (z : Int) (t : Nat) := B ++ List.replicate t z

/-- Natural subtraction clips the right hand side at zero. -/
def bound (B : List Int) (d z : Int) : Nat :=
  (B.length+1) - (B.count d + 2*B.count z)

theorem mirrorDeadline (B : List Int) (d z : Int) (t u : Nat)
    (hd : 0 < d) (dz : d < z) (low : ∀ x ∈ B, d ≤ x)
    (mult : 2 ≤ B.count d) (hit : One (added B z t))
    (hu : bound B d z ≤ u) : One (added B z u) := by
  obtain ⟨W,perm,f,hf,hw⟩ := hit
  have eqd : W.count d = B.count d := by
    rw [perm.count_eq]
    simp [added,List.count_append,List.count_replicate,beq_iff_eq,Ne.symm (show d ≠ z by omega)]
  have eqz : W.count z = B.count z + t := by
    rw [perm.count_eq]
    simp [added,List.count_append,List.count_replicate]
  have len : W.length=B.length+t := by simpa [added] using perm.length_eq
  obtain ⟨P,h,s,r,v,b,j⟩ := capPrefix W d z f hd (show d ≠ z by omega) (by omega) hw hf
  have counts : ∀ x, P.count x ≤ (added B z u).count x := by
    intro x
    by_cases xz : x=z
    · subst x
      unfold bound at hu
      simp only [added,List.count_append,List.count_replicate,beq_self_eq_true,if_true]
      omega
    · have l := s.count_le x
      rw [perm.count_eq] at l
      simpa [added,List.count_append,List.count_replicate,beq_iff_eq,Ne.symm xz] using l
  obtain ⟨T,p⟩ := fill _ _ counts
  have ht : ∀ x ∈ T, h < x := by
    intro x hx
    have e := p.mem_iff.mp (List.mem_append_right P hx)
    simp only [added,List.mem_append,List.mem_replicate] at e
    rcases e with a|⟨_,a⟩
    · exact Int.lt_of_lt_of_le b (low x a)
    · omega
  obtain ⟨S,g,ps,rs,hg⟩ := finishSorted _ _ ht v
  exact ⟨P++S,(ps.append_left P).trans p,g,hg,extend _ _ _ h g r v rs⟩

#print axioms mirrorDeadline

theorem allBaseDeadline (B : List Int) (d z : Int) (t u : Nat)
    (hd : 0 < d) (dz : d < z) (low : ∀ x ∈ B, d ≤ x)
    (member : d ∈ B) (hit : One (added B z t))
    (hu : B.length - 1 ≤ u) : One (added B z u) := by
  by_cases mult : 2 ≤ B.count d
  · exact mirrorDeadline B d z t u hd dz low mult hit (by unfold bound; omega)
  have cnt := List.count_pos_iff.mpr member
  have mem : d ∈ added B z u := List.mem_append_left _ member
  have cut := List.perm_cons_erase mem
  have n : (added B z u).count d = B.count d := by
    simp [added,List.count_append,List.count_replicate,beq_iff_eq,show z ≠ d by omega]
  have rem : ((added B z u).erase d).count d = 0 := by
    rw [cut.count_eq,List.count_cons_self] at n
    omega
  have tl : ∀ x ∈ (added B z u).erase d, d < x := by
    intro x hx
    have neq : x ≠ d := by
      intro e; subst x; exact (List.count_eq_zero.mp rem) hx
    have e := List.erase_sublist.subset hx
    simp only [added,List.mem_append,List.mem_replicate] at e
    rcases e with a|⟨_,a⟩
    · have := low x a; omega
    · omega
  obtain ⟨S,g,ps,rs,hg⟩ := finishSorted _ _ tl hd
  exact ⟨d::S,(ps.cons d).trans cut.symm,g,hg,fun _ => hd,by simpa using rs⟩

theorem shiftedSharp (k m r₀ t : Nat) (hk : 0<k) (hm : 2 ≤ m) :
    let B := walls k m r₀
    let z := Z k
    bound B 2 z = k-r₀ ∧
    (Free (added B z t) ↔ k-r₀ ≤ t) ∧
    (Interlace (added B z t) ↔ k-r₀ ≤ t) ∧
    (One (added B z t) ↔ k-r₀ ≤ t) := by
  dsimp only
  have combine : added (walls k m r₀) (Z k) t = walls k m (r₀+t) := by
    unfold added walls
    rw [List.append_assoc]
    have rep : ∀ n : Nat, List.replicate n (Z k) ++ List.replicate t (Z k)
        = List.replicate (n+t) (Z k) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.cons_append,ih,List.replicate_succ]
    exact congrArg (base k m ++ ·) (rep r₀)
  rw [combine]
  obtain ⟨_,f,i,q⟩ := sharpFamily k m (r₀+t) hk hm
  have good : (k-r₀ ≤ t) ↔ (k ≤ r₀+t) := by omega
  refine ⟨?_,f.trans good.symm,i.trans good.symm,q.trans good.symm⟩
  have z2 : Z k ≠ 2 := by unfold Z; omega
  have y2 : Y k ≠ 2 := by unfold Y Z; omega
  have yz : Y k ≠ Z k := by unfold Y; omega
  simp [bound,walls,base,List.count_append,List.count_replicate,beq_iff_eq,z2,y2,yz,Ne.symm z2]
  omega

#print axioms allBaseDeadline
#print axioms shiftedSharp

end Waiting
