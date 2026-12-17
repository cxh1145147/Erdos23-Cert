import Erdos23.FlipArithmeticN4

/-!
# Root profiles for the degree seven and eight branches

Pairs are ordered by decreasing degree, then increasing residual degree.
The search keeps the chosen prefix backwards. Only a complete row is reversed.
The arithmetic certificates are applied to the unchosen suffix.
-/

namespace Erdos23

abbrev RootProfile := List (ℕ × ℕ)

def drLE (x y : ℕ × ℕ) : Prop :=
  x.1 > y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

private def drCmp (x y : ℕ × ℕ) : Bool :=
  Nat.blt y.1 x.1 || (Nat.beq x.1 y.1 && Nat.ble x.2 y.2)

private theorem drCmp_spec (x y : ℕ × ℕ) : drCmp x y = true ↔ drLE x y := by
  simp [drCmp, drLE, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq]

noncomputable def sortedProfileOfFinset {V : Type*} (R : Finset V) (deg r : V → ℕ) :
    RootProfile :=
  (R.toList.map fun x => (deg x, r x)).mergeSort drCmp

theorem sortedProfileOfFinset_spec {V : Type*} (R : Finset V) (deg r : V → ℕ) :
    (sortedProfileOfFinset R deg r).Pairwise drLE ∧
    (sortedProfileOfFinset R deg r).Perm (R.toList.map fun x => (deg x, r x)) := by
  refine ⟨?_, List.mergeSort_perm _ _⟩
  apply List.Pairwise.imp (fun {x y} => (drCmp_spec x y).mp)
  apply List.pairwise_mergeSort
  · simp only [drCmp_spec, drLE]
    intros
    omega
  · simp only [Bool.or_eq_true, drCmp_spec, drLE]
    intros
    omega

def drWeight (x : ℕ × ℕ) := 2 * x.2 - x.1
def drF (x : ℕ × ℕ) := flipTerm x.2 x.1
def drG (x : ℕ × ℕ) := twoStepTerm x.2 x.1
def count7 (z : RootProfile) := z.countP (fun x => Nat.beq x.1 7)
def count8 (z : RootProfile) := z.countP (fun x => Nat.beq x.1 8)
def flipCap (k : ℕ) := 3 * k - 1

structure ValidProfile (D p k m : ℕ) (z : RootProfile) : Prop where
  sorted : z.Pairwise drLE
  len : z.length = 19 - D
  eight : count8 z = p
  bounds : ∀ x ∈ z, x.1 ≤ D ∧ x.2 ≤ min 6 x.1 ∧ drWeight x ≤ k
  degrees : (z.map Prod.fst).sum = m + 17 + k - D
  residual : (z.map Prod.snd).sum = 34 + 2 * k
  flip : (z.map drF).sum ≤ (19 - D) * k
  twoStep : (z.map drG).sum ≤ (D - 1) * k + m - 17
  weight : k ≤ 3 → (z.map drWeight).sum ≤ flipCap k
  eightWeight : ((z.filter fun x => x.1 == 8).map drWeight).sum ≤ k
  heavy : z.countP (fun x => Nat.blt k (2 * drWeight x)) ≤ 2

private def insertW (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | a :: l => bif Nat.ble w a then w :: a :: l else a :: insertW w l

private def eligible (D : ℕ) (x : ℕ × ℕ) : RootProfile → List ℕ
  | [] => []
  | y :: ys =>
    let ws := eligible D x ys
    bif Nat.blt 0 y.2 && Nat.ble (x.1 - x.2 + (y.1 - y.2)) D &&
        (Nat.blt x.1 8 || Nat.blt y.1 8)
    then insertW (drWeight y) ws else ws

/-- The two lists on either side of the distinguished occurrence exclude
exactly that occurrence, including in the presence of repeated pairs. -/
private def checkJ (D k : ℕ) (prev : RootProfile) : RootProfile → Bool
  | [] => true
  | x :: xs =>
    let ws := (eligible D x prev).foldr insertW (eligible D x xs)
    Nat.ble x.2 ws.length && Nat.ble (ws.take x.2).sum k && checkJ D k (x :: prev) xs

def okBool (D k m : ℕ) (z : RootProfile) : Bool :=
  let W := z.foldl (fun a x => a + drWeight x) 0
  let b := m - 59 - k
  (Nat.blt 3 k || Nat.ble W (flipCap k)) &&
  z.all (fun x => Nat.blt 3 (k - drWeight x) ||
    Nat.ble (W - drWeight x - k) (flipCap (k - drWeight x))) &&
  Nat.ble (z.countP fun x => Nat.blt k (2 * drWeight x)) 2 &&
  Nat.ble (z.foldl (fun a x => bif Nat.beq x.1 8 then a + drWeight x else a) 0) k &&
  Nat.ble (z.foldl (fun a x => bif Nat.blt D (2 * (x.1 - x.2)) then a + x.2 else a) 0)
    (17 + k) &&
  (!Nat.beq D 7 || (z.all (fun x => Nat.ble (bif Nat.ble b 2 then b else 2) (x.1 - x.2)) &&
    Nat.ble (z.foldl (fun a x => a + (b - (x.1 - x.2)) * (3 - x.2)) 0) b)) &&
  checkJ D k [] z

def drList (D k : ℕ) : RootProfile :=
  ((List.range (D + 1)).reverse.flatMap fun d =>
    (List.range (min 6 d + 1)).map fun r => (d, r)).filter fun x => Nat.ble (drWeight x) k

private theorem drList_sorted (D k : ℕ) : (drList D k).Pairwise drLE := by
  apply List.Pairwise.filter
  rw [List.pairwise_flatMap]
  constructor
  · intro d _
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => Or.inr ⟨rfl, h.le⟩
  · rw [List.pairwise_reverse]
    apply List.pairwise_lt_range.imp
    intro a b hab x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl hab

private def feasible (n h s y F G : ℕ) : Bool :=
  Nat.ble h n && Nat.ble s (7*n + h) && Nat.ble y (6*n) &&
  Nat.ble (11*y) (F + 4*s + 12*n + h) &&
  Nat.ble (31*y) (4*F + 3*G + 6*s + 39*n + 13*h)

private def isEight (x : ℕ × ℕ) : ℕ := bif Nat.beq x.1 8 then 1 else 0

private def canTake (x : ℕ × ℕ) (h s y F G : ℕ) : Bool :=
  Nat.ble (isEight x) h && Nat.ble x.1 s && Nat.ble x.2 y &&
  Nat.ble (drF x) F && Nat.ble (drG x) G

/-- Each edge consumes a slot or drops the first available type.
At a leaf we may short-circuit on the conclusion before evaluating the expensive J test. -/
def genCheck (D k m : ℕ) (pred : RootProfile → Bool) (fuel : ℕ)
    (ts cur : RootProfile) (n h s y F G : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | t + 1 =>
    bif Nat.beq n 0 then
      !Nat.beq s 0 || !Nat.beq y 0 || !Nat.beq h 0 ||
        pred cur.reverse || !okBool D k m cur.reverse
    else match ts with
    | [] => true
    | x :: xs =>
      !Nat.ble s (n * x.1) || !feasible n h s y F G ||
      ((!canTake x h s y F G ||
        genCheck D k m pred t (x :: xs) (x :: cur) (n-1) (h-isEight x)
          (s-x.1) (y-x.2) (F-drF x) (G-drG x)) &&
        genCheck D k m pred t xs cur n h s y F G)

def profileCheck (D p k m : ℕ) (pred : RootProfile → Bool) : Bool :=
  let ts := drList D k
  let n := 19 - D
  genCheck D k m pred (n + ts.length + 1) ts [] n p (m+17+k-D) (34+2*k)
    (n*k) ((D-1)*k+m-17)

private theorem eight_cons (x : ℕ × ℕ) (l : RootProfile) :
    count8 (x :: l) = isEight x + count8 l := by
  simp only [count8, List.countP_cons, isEight, Bool.cond_eq_ite, Nat.add_comm]

private theorem suffix_bounds (l : RootProfile)
    (hb : ∀ x ∈ l, x.1 ≤ 8 ∧ x.2 ≤ min 6 x.1) :
    (l.map Prod.fst).sum ≤ 7*l.length + count8 l ∧
    (l.map Prod.snd).sum ≤ 6*l.length ∧
    11*(l.map Prod.snd).sum ≤ (l.map drF).sum + 4*(l.map Prod.fst).sum +
      12*l.length + count8 l ∧
    31*(l.map Prod.snd).sum ≤ 4*(l.map drF).sum + 3*(l.map drG).sum +
      6*(l.map Prod.fst).sum + 39*l.length + 13*count8 l := by
  induction l with
  | nil => simp [count8]
  | cons x l ih =>
    obtain ⟨hd, hr⟩ := hb x (by simp)
    specialize ih fun a ha => hb a (List.mem_cons_of_mem _ ha)
    have h₁ := joint_fg_bound1 x.2 x.1 (by omega) hd
    have h₂ := joint_fg_bound2 x.2 x.1 (by omega) hd
    have e : (if 8 ≤ x.1 then 1 else 0) = isEight x ∧
        (if 8 ≤ x.1 then 13 else 0) = 13 * isEight x ∧ x.1 ≤ 7 + isEight x := by
      simp only [isEight, Bool.cond_eq_ite, Nat.beq_eq]
      split_ifs <;> omega
    rw [e.1] at h₁
    rw [e.2.1] at h₂
    simp only [List.map_cons, List.sum_cons, List.length_cons, eight_cons, drF, drG] at ih ⊢
    omega

/-- The joint inequalities are consequences of the pointwise domain alone. -/
theorem ValidProfile.joint {D p k m : ℕ} {z : RootProfile}
    (v : ValidProfile D p k m z) (hd : D ≤ 8) :
    11*(z.map Prod.snd).sum ≤ (z.map drF).sum + 4*(z.map Prod.fst).sum +
      12*z.length + p ∧
    31*(z.map Prod.snd).sum ≤ 4*(z.map drF).sum + 3*(z.map drG).sum +
      6*(z.map Prod.fst).sum + 39*z.length + 13*p := by
  rw [← v.eight]
  exact (suffix_bounds z fun x hx =>
    ⟨(v.bounds x hx).1.trans hd, (v.bounds x hx).2.1⟩).2.2

private theorem can_finish (l : RootProfile) (F G : ℕ)
    (hb : ∀ x ∈ l, x.1 ≤ 8 ∧ x.2 ≤ min 6 x.1)
    (hf : (l.map drF).sum ≤ F) (hg : (l.map drG).sum ≤ G) :
    feasible l.length (count8 l) (l.map Prod.fst).sum (l.map Prod.snd).sum F G = true := by
  have h := suffix_bounds l hb
  have hc : count8 l ≤ l.length := List.countP_le_length
  simp only [feasible, Bool.and_eq_true, Nat.ble_eq]
  omega

private theorem degree_cap (l : RootProfile) (x : ℕ × ℕ)
    (h : ∀ a ∈ l, drLE x a) : (l.map Prod.fst).sum ≤ l.length * x.1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    specialize ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    unfold drLE at ha
    omega

private theorem gen_suffix (D k m : ℕ) (pred : RootProfile → Bool)
    (fuel : ℕ) (ts cur l : RootProfile) (F G : ℕ)
    (fuel_ok : l.length + ts.length < fuel)
    (ht : ts.Pairwise drLE) (hl : l.Pairwise drLE)
    (sub : ∀ a ∈ l, a ∈ ts)
    (hb : ∀ x ∈ l, x.1 ≤ 8 ∧ x.2 ≤ min 6 x.1)
    (hf : (l.map drF).sum ≤ F) (hg : (l.map drG).sum ≤ G)
    (hok : okBool D k m (cur.reverse ++ l) = true)
    (run : genCheck D k m pred fuel ts cur l.length (count8 l)
      (l.map Prod.fst).sum (l.map Prod.snd).sum F G = true) :
    pred (cur.reverse ++ l) = true := by
  induction fuel generalizing ts cur l F G with
  | zero => omega
  | succ t ih =>
    cases l with
    | nil =>
      simp only [List.append_nil] at hok ⊢
      simpa [genCheck, count8, hok] using run
    | cons a l =>
      cases ts with
      | nil => simpa using sub a (by simp)
      | cons x xs =>
        have cap := degree_cap (a :: l) x (by
          intro b h
          rcases List.mem_cons.mp (sub b h) with rfl | hy
          · exact Or.inr ⟨rfl, le_rfl⟩
          · exact (List.pairwise_cons.mp ht).1 b hy)
        have good := can_finish _ F G hb hf hg
        have hn : Nat.beq (a :: l).length 0 = false := rfl
        have hc := Nat.ble_eq.mpr cap
        rw [genCheck, hn] at run
        simp only [Bool.cond_false, hc, good, Bool.not_true, Bool.false_or, Bool.and_eq_true] at run
        by_cases he : a = x
        · subst x
          have take : canTake a (count8 (a :: l)) ((a :: l).map Prod.fst).sum
              ((a :: l).map Prod.snd).sum F G = true := by
            simp only [canTake, Bool.and_eq_true, Nat.ble_eq, eight_cons,
              List.map_cons, List.sum_cons] at hf hg ⊢
            omega
          have step := run.1
          rw [take] at step
          simp only [Bool.not_true, Bool.false_or, List.length_cons, Nat.add_sub_cancel,
            eight_cons, List.map_cons, List.sum_cons, Nat.add_sub_cancel_left] at step
          simp only [List.length_cons] at fuel_ok
          simp only [List.map_cons, List.sum_cons] at hf hg
          have h := ih (a :: xs) (a :: cur) l (F - drF a) (G - drG a)
            (by simp only [List.length_cons]; omega) ht (List.pairwise_cons.mp hl).2
            (fun b h => sub b (List.mem_cons_of_mem _ h))
            (fun b h => hb b (List.mem_cons_of_mem _ h)) (by omega) (by omega)
            (by simpa using hok) step
          simpa using h
        · refine ih xs cur (a :: l) F G (by simp only [List.length_cons] at *; omega)
            (List.pairwise_cons.mp ht).2 hl ?_ hb hf hg hok run.2
          intro b h
          rcases List.mem_cons.mp (sub b h) with rfl | h'
          · have ha := (List.pairwise_cons.mp ht).1 a
              ((List.mem_cons.mp (sub a (by simp))).resolve_left he)
            have hab := (List.pairwise_cons.mp hl).1 _ ((List.mem_cons.mp h).resolve_left
              (Ne.symm he))
            unfold drLE at ha hab
            exact (he (Prod.ext (by omega) (by omega))).elim
          · exact h'

/-- Soundness of the universal test, equivalently completeness of the enumeration. -/
theorem genCheck_sound {D p k m : ℕ} {z : RootProfile} {pred : RootProfile → Bool}
    (hd : D ≤ 8) (v : ValidProfile D p k m z) (hok : okBool D k m z = true)
    (run : profileCheck D p k m pred = true) : pred z = true := by
  unfold profileCheck at run
  have sub : ∀ a ∈ z, a ∈ drList D k := by
    intro a ha
    obtain ⟨h₁, h₂, h₃⟩ := v.bounds a ha
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a.1,
      List.mem_reverse.mpr (List.mem_range.mpr (by omega)),
      List.mem_map.mpr ⟨a.2, List.mem_range.mpr (by omega), rfl⟩⟩, Nat.ble_eq.mpr h₃⟩
  refine gen_suffix D k m pred (19-D + (drList D k).length + 1) (drList D k) [] z
    ((19-D)*k) ((D-1)*k+m-17) (by rw [v.len]; omega) (drList_sorted D k)
    v.sorted sub (fun a ha => ⟨(v.bounds a ha).1.trans hd, (v.bounds a ha).2.1⟩)
    v.flip v.twoStep hok ?_
  rw [v.len, v.eight, v.degrees, v.residual]
  exact run

/-! ## Degree seven -/

def opt7Profiles : List (ℕ × ℕ × RootProfile) :=
  [(67, 14, [(7,3),(7,3),(7,3),(7,3),(7,3),(7,3),(7,5),(7,5),(6,3),(6,3),(6,3),(6,3)]),
   (67, 15, [(7,3),(7,3),(7,3),(7,3),(7,3),(7,3),(7,5),(7,5),(6,3),(6,3),(6,3),(6,3)]),
   (68, 16, [(7,3),(7,3),(7,3),(7,3),(7,3),(7,3),(7,4),(7,4),(7,4),(6,2),(6,4),(6,4)]),
   (68, 16, [(7,3),(7,3),(7,3),(7,3),(7,3),(7,4),(7,4),(7,4),(7,5),(6,2),(6,3),(6,3)]),
   (68, 16, [(7,3),(7,3),(7,3),(7,3),(7,4),(7,4),(7,4),(7,4),(7,4),(6,2),(6,2),(6,4)]),
   (69, 18, [(7,3),(7,3),(7,3),(7,3),(7,3),(7,3),(7,4),(7,4),(7,4),(7,4),(6,2),(6,4)]),
   (69, 18, [(7,3),(7,3),(7,3),(7,3),(7,3),(7,3),(7,4),(7,4),(7,4),(7,5),(6,2),(6,3)]),
   (69, 18, [(7,3),(7,3),(7,3),(7,3),(7,4),(7,4),(7,4),(7,4),(7,4),(7,4),(6,2),(6,2)])]

def sevenParams (m q : ℕ) : Prop :=
  (m = 67 ∧ (q = 14 ∨ q = 15)) ∨ (m = 68 ∧ q = 16) ∨ (m = 69 ∧ q = 18)

private def params7 (m q : ℕ) : Bool :=
  (Nat.beq m 67 && (Nat.beq q 14 || Nat.beq q 15)) ||
  (Nat.beq m 68 && Nat.beq q 16) || (Nat.beq m 69 && Nat.beq q 18)

private def bounds7 (m : ℕ) (z : RootProfile) : Bool :=
  z.all (fun x => !Nat.beq x.1 7 || (Nat.ble 2 x.2 && (!Nat.beq m 69 || Nat.ble 3 x.2))) &&
  Nat.ble (z.count (7,2)) (bif Nat.beq m 67 then 1 else bif Nat.beq m 68 then 2 else 0)

private def test7 (k m : ℕ) (z : RootProfile) : Bool :=
  let c := 8 + count7 z
  let t := 66 + k - m
  (List.range 20).all fun q =>
    let a := c - q
    !(Nat.ble 1 q && Nat.ble (2*m) (120+q) && Nat.ble q c && Nat.ble a 7 &&
      Nat.ble a t && Nat.ble t (7*a)) ||
    ((!Nat.ble (q*t) (6*(140-2*m)-2*(120+q-2*m)) ||
      (Nat.beq k 3 && opt7Profiles.contains (m,q,z))) &&
      (!params7 m q || bounds7 m z))

private def group7 (k : ℕ) : Bool :=
  (List.range 12).all fun i => profileCheck 7 0 k (58+i) (test7 k (58+i))

private theorem cert7_0 : group7 0 = true := by decide +kernel
private theorem cert7_1 : group7 1 = true := by decide +kernel
private theorem cert7_2 : group7 2 = true := by decide +kernel
private theorem cert7_3 : group7 3 = true := by decide +kernel
private theorem cert7_4 : group7 4 = true := by decide +kernel
private theorem cert7_5 : group7 5 = true := by decide +kernel
private theorem cert7_6 : group7 6 = true := by decide +kernel
private theorem cert7_7 : group7 7 = true := by decide +kernel
private theorem cert7_8 : group7 8 = true := by decide +kernel
private theorem cert7_9 : group7 9 = true := by decide +kernel
private theorem cert7_10 : group7 10 = true := by decide +kernel

private theorem group7_pass (k : ℕ) (hk : k ≤ 10) : group7 k = true := by
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert7_0
  · exact cert7_1
  · exact cert7_2
  · exact cert7_3
  · exact cert7_4
  · exact cert7_5
  · exact cert7_6
  · exact cert7_7
  · exact cert7_8
  · exact cert7_9
  · exact cert7_10

private theorem extract7 {k m q : ℕ} {z : RootProfile}
    (hk : k ≤ 10) (lo : 58 ≤ m) (hi : m ≤ 69)
    (hq : 1 ≤ q) (hq' : q ≤ 19) (hmq : 2*m ≤ 120+q)
    (v : ValidProfile 7 0 k m z) (hok : okBool 7 k m z = true)
    (hc : q ≤ 8 + count7 z) (ha : 8 + count7 z - q ≤ 7)
    (hl : 8 + count7 z - q ≤ 66+k-m) (hu : 66+k-m ≤ 7*(8 + count7 z - q)) :
    (q*(66+k-m) ≤ 6*(140-2*m)-2*(120+q-2*m) → k = 3 ∧ (m,q,z) ∈ opt7Profiles) ∧
    (sevenParams m q → bounds7 m z = true) := by
  have run := List.all_eq_true.mp (group7_pass k hk) (m-58) (List.mem_range.mpr (by omega))
  rw [show 58 + (m-58) = m by omega] at run
  have h := List.all_eq_true.mp (genCheck_sound (by decide) v hok run) q
    (List.mem_range.mpr (by omega))
  simp only [Nat.ble_eq.mpr hq, Nat.ble_eq.mpr hmq, Nat.ble_eq.mpr hc, Nat.ble_eq.mpr ha,
    Nat.ble_eq.mpr hl, Nat.ble_eq.mpr hu, Bool.true_and, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at h
  constructor
  · intro ht
    simpa only [Nat.ble_eq.mpr ht, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Nat.beq_eq, List.contains_iff_mem] using h.1
  · intro hp
    have hpar : params7 m q = true := by
      simpa only [params7, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, or_assoc,
        sevenParams] using hp
    simpa only [hpar, Bool.not_true, Bool.false_or] using h.2

theorem d7_opt_root_classified {k m q : ℕ} {z : RootProfile}
    (hk : k ≤ 10) (lo : 58 ≤ m) (hi : m ≤ 69)
    (hq : 1 ≤ q) (hq' : q ≤ 19) (hmq : 2*m ≤ 120+q)
    (v : ValidProfile 7 0 k m z) (hok : okBool 7 k m z = true)
    (hc : q ≤ 8 + count7 z) (ha : 8 + count7 z - q ≤ 7)
    (hl : 8 + count7 z - q ≤ 66+k-m) (hu : 66+k-m ≤ 7*(8 + count7 z - q))
    (ht : q*(66+k-m) ≤ 6*(140-2*m)-2*(120+q-2*m)) :
    k = 3 ∧ (m,q,z) ∈ opt7Profiles :=
  (extract7 hk lo hi hq hq' hmq v hok hc ha hl hu).1 ht

theorem d7_arb_root_bounds {k m q : ℕ} {z : RootProfile}
    (hk : k ≤ 10) (hp : sevenParams m q)
    (v : ValidProfile 7 0 k m z) (hok : okBool 7 k m z = true)
    (hc : q ≤ 8 + count7 z) (ha : 8 + count7 z - q ≤ 7)
    (hl : 8 + count7 z - q ≤ 66+k-m) (hu : 66+k-m ≤ 7*(8 + count7 z - q)) :
    (∀ x ∈ z, x.1 = 7 → 2 ≤ x.2 ∧ (m = 69 → 3 ≤ x.2)) ∧
    z.count (7,2) ≤ (if m = 67 then 1 else if m = 68 then 2 else 0) := by
  unfold sevenParams at hp
  have h := (extract7 hk (by omega) (by omega) (by omega) (by omega) (by omega)
    v hok hc ha hl hu).2 hp
  simp only [bounds7, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Bool.cond_eq_ite,
    Nat.beq_eq] at h
  refine ⟨fun x hx hd => ?_, h.2⟩
  have he := h.1 x hx
  rw [Nat.beq_eq.mpr hd] at he
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at he
  exact ⟨he.1, fun hm => by simpa [hm, Nat.ble_eq] using he.2⟩

/-! ## Degree eight -/

def high8 (z : RootProfile) : List ℕ :=
  (z.filter fun x => Nat.beq x.1 8).map Prod.snd

def low8 (z : RootProfile) : RootProfile := z.filter fun x => Nat.blt x.1 8

def capL (p : ℕ) (L : RootProfile) : ℕ :=
  (L.map fun x => bif Nat.blt x.1 7 then min p x.2 else 0).sum

def greedyL (L : RootProfile) : ℕ :=
  (L.map fun x => min x.2 (min 3 (x.1 / 2))).sum

/-- Tests (51)–(57) for a given split. Move terms across (54)–(57)
to preserve the integer comparisons even for zero residual degrees. -/
private def splitB (p k : ℕ) (H : List ℕ) (active : ℕ) (B T : RootProfile) : Bool :=
  let forced := B.countP fun x => Nat.beq x.1 7 && Nat.beq x.2 (6-p)
  Nat.ble ((B.map fun x => 2*x.2+2-x.1).sum) (k+7) &&
  Nat.ble 17 ((T.map fun x => min 3 x.2).sum + (H.map fun r => min r (8-r)).sum) &&
  B.all (fun x => !Nat.beq x.1 7 || Nat.ble x.2 (6-p)) &&
  Nat.ble ((B.map fun x => bif Nat.beq x.1 7 then x.2 else 0).sum + H.sum)
    (17+k + count7 B) &&
  Nat.ble (17+k + (active - count7 B)) ((T.map Prod.snd).sum + H.sum) &&
  T.all (fun x => Nat.ble forced x.2) && Nat.ble forced active &&
  Nat.ble (active + T.countP (fun x => Nat.beq x.1 7 && Nat.beq x.2 forced))
    (count7 B + count7 T)

private def chooseB (p k : ℕ) (H : List ℕ) (active need : ℕ)
    (B T : RootProfile) : RootProfile → Bool
  | [] => Nat.beq need 0 && splitB p k H active B T
  | x :: xs =>
    (Nat.blt 0 need && (!Nat.beq x.1 7 || Nat.ble x.2 (6-p)) &&
      chooseB p k H active (need-1) (x :: B) T xs) ||
    (Nat.ble need xs.length && chooseB p k H active need B (x :: T) xs)

def checkBBool (p k : ℕ) (H : List ℕ) (L : RootProfile) (active : ℕ) : Bool :=
  chooseB p k H active 6 [] [] L

def surv8Profiles : ℕ → List (ℕ × ℕ × RootProfile)
  | 2 =>
    [(68, 0, [(8,4),(8,4),(7,3),(7,3),(7,3),(7,3),(7,3),(7,3),(7,3),(6,2),(6,3)]),
     (68, 1, [(8,4),(8,4),(7,3),(7,3),(7,3),(7,3),(7,3),(7,3),(7,4),(7,4),(6,2)]),
     (67, 2, [(8,3),(8,3),(7,3),(7,3),(7,3),(7,4),(7,4),(7,4),(7,4),(7,4),(6,3)]),
     (67, 3, [(8,3),(8,3),(7,3),(7,3),(7,4),(7,4),(7,4),(7,4),(7,4),(7,4),(7,4)])]
  | 3 =>
    [(67, 0, [(8,3),(8,4),(8,4),(7,3),(7,3),(7,3),(7,3),(6,2),(6,3),(6,3),(6,3)]),
     (68, 1, [(8,3),(8,4),(8,4),(7,2),(7,3),(7,3),(7,3),(7,4),(7,4),(6,3),(6,3)]),
     (66, 2, [(8,3),(8,3),(8,3),(7,4),(7,4),(7,4),(7,4),(7,4),(6,3),(6,3),(6,3)]),
     (67, 2, [(8,3),(8,3),(8,3),(7,3),(7,4),(7,4),(7,4),(7,4),(7,4),(6,3),(6,3)]),
     (67, 2, [(8,3),(8,3),(8,4),(7,3),(7,3),(7,4),(7,4),(7,4),(7,4),(6,3),(6,3)]),
     (67, 2, [(8,3),(8,3),(8,4),(7,3),(7,4),(7,4),(7,4),(7,4),(7,4),(6,2),(6,3)]),
     (67, 2, [(8,3),(8,4),(8,4),(7,3),(7,3),(7,3),(7,3),(7,4),(7,4),(6,3),(6,4)]),
     (67, 2, [(8,4),(8,4),(8,4),(7,3),(7,3),(7,3),(7,3),(7,3),(7,3),(6,4),(6,4)]),
     (66, 3, [(8,3),(8,3),(8,3),(7,4),(7,4),(7,4),(7,4),(7,4),(7,4),(7,4),(5,3)]),
     (67, 3, [(8,3),(8,3),(8,3),(7,4),(7,4),(7,4),(7,4),(7,4),(7,4),(7,4),(6,3)]),
     (67, 3, [(8,3),(8,3),(8,4),(7,3),(7,3),(7,4),(7,4),(7,4),(7,4),(7,4),(6,4)])]
  | 4 =>
    [(66, 1, [(8,3),(8,3),(8,3),(8,4),(7,4),(7,4),(6,3),(6,3),(6,3),(6,3),(6,3)]),
     (66, 2, [(8,3),(8,3),(8,3),(8,4),(7,4),(7,4),(7,4),(7,4),(6,3),(6,3),(5,3)]),
     (67, 2, [(8,3),(8,3),(8,3),(8,4),(7,4),(7,4),(7,4),(7,4),(6,3),(6,3),(6,3)]),
     (67, 2, [(8,3),(8,3),(8,4),(8,4),(7,3),(7,3),(7,4),(7,4),(6,3),(6,3),(6,4)]),
     (66, 3, [(8,3),(8,3),(8,4),(8,4),(7,3),(7,4),(7,4),(7,4),(6,3),(6,4),(6,4)]),
     (65, 4, [(8,3),(8,3),(8,4),(8,4),(7,4),(7,4),(7,4),(7,4),(6,4),(6,4),(6,4)]),
     (63, 6, [(8,4),(8,4),(8,4),(8,4),(7,4),(7,4),(7,4),(7,4),(6,4),(6,5),(6,5)])]
  | 5 =>
    [(66, 2, [(8,3),(8,3),(8,4),(8,4),(8,4),(7,3),(6,3),(6,3),(6,3),(6,4),(6,4)])]
  | _ => []

private def base8 (p k m n : ℕ) (H : List ℕ) (L : RootProfile) : Bool :=
  let u := n - count7 L
  Nat.ble (count7 L) n && H.all (Nat.ble u) &&
  Nat.ble (8-u) (73+k-m) && Nat.ble (5*u) (m-17-8*(p+1)) &&
  (Nat.beq u 0 || Nat.ble 2 (H.count 4))

/-- Equation (50) applies even when u = 0. Only (51)–(57) require u > 0. -/
def LocalFilter8 (p k m : ℕ) (z : RootProfile) : Prop :=
  let H := high8 z
  let L := low8 z
  17 ≤ greedyL L ∧ ∃ n, 2*m-120-2*(p+1) ≤ n ∧ n ≤ 20-(p+1) ∧
    count7 L ≤ n ∧
    let u := n - count7 L
    (∀ r ∈ H, u ≤ r) ∧ 8-u ≤ 73+k-m ∧ 5*u ≤ m-17-8*(p+1) ∧
    (u = 0 ∨ 2 ≤ H.count 4) ∧
    ∃ active ≤ n-u, H.sum ≤ capL p L + active ∧
      (u = 0 ∨ checkBBool p k H L active = true)

private def local8 (p k m : ℕ) (z : RootProfile) : Bool :=
  let H := high8 z
  let L := low8 z
  let c := count7 L
  Nat.ble H.sum (capL p L + c) && Nat.ble 17 (greedyL L) &&
  (List.range (20-(p+1)+1)).any fun n =>
    Nat.ble (2*m-120-2*(p+1)) n && base8 p k m n H L &&
    (List.range (c+1)).any fun a =>
      Nat.ble H.sum (capL p L + a) && (Nat.beq (n-c) 0 || checkBBool p k H L a)

private def test8 (p k m : ℕ) (z : RootProfile) : Bool :=
  (high8 z).all (Nat.ble 3) &&
    (!Nat.ble (17+8*(p+1)) m || !local8 p k m z || (surv8Profiles p).contains (m,k,z))

private def group8 (p k : ℕ) : Bool :=
  (List.range 15).all fun i =>
    let m := 58+i
    !Nat.ble m (68+p-k) || profileCheck 8 p k m (test8 p k m)

private theorem cert8_1_0 : group8 1 0 = true := by decide +kernel
private theorem cert8_1_1 : group8 1 1 = true := by decide +kernel
private theorem cert8_1_2 : group8 1 2 = true := by decide +kernel
private theorem cert8_1_3 : group8 1 3 = true := by decide +kernel
private theorem cert8_1_4 : group8 1 4 = true := by decide +kernel
private theorem cert8_1_5 : group8 1 5 = true := by decide +kernel
private theorem cert8_1_6 : group8 1 6 = true := by decide +kernel
private theorem cert8_1_7 : group8 1 7 = true := by decide +kernel
private theorem cert8_1_8 : group8 1 8 = true := by decide +kernel

private theorem cert8_2_0 : group8 2 0 = true := by decide +kernel
private theorem cert8_2_1 : group8 2 1 = true := by decide +kernel
private theorem cert8_2_2 : group8 2 2 = true := by decide +kernel
private theorem cert8_2_3 : group8 2 3 = true := by decide +kernel
private theorem cert8_2_4 : group8 2 4 = true := by decide +kernel
private theorem cert8_2_5 : group8 2 5 = true := by decide +kernel
private theorem cert8_2_6 : group8 2 6 = true := by decide +kernel
private theorem cert8_2_7 : group8 2 7 = true := by decide +kernel
private theorem cert8_2_8 : group8 2 8 = true := by decide +kernel

private theorem cert8_3_0 : group8 3 0 = true := by decide +kernel
private theorem cert8_3_1 : group8 3 1 = true := by decide +kernel
private theorem cert8_3_2 : group8 3 2 = true := by decide +kernel
private theorem cert8_3_3 : group8 3 3 = true := by decide +kernel
private theorem cert8_3_4 : group8 3 4 = true := by decide +kernel
private theorem cert8_3_5 : group8 3 5 = true := by decide +kernel
private theorem cert8_3_6 : group8 3 6 = true := by decide +kernel
private theorem cert8_3_7 : group8 3 7 = true := by decide +kernel
private theorem cert8_3_8 : group8 3 8 = true := by decide +kernel

private theorem cert8_4_0 : group8 4 0 = true := by decide +kernel
private theorem cert8_4_1 : group8 4 1 = true := by decide +kernel
private theorem cert8_4_2 : group8 4 2 = true := by decide +kernel
private theorem cert8_4_3 : group8 4 3 = true := by decide +kernel
private theorem cert8_4_4 : group8 4 4 = true := by decide +kernel
private theorem cert8_4_5 : group8 4 5 = true := by decide +kernel
private theorem cert8_4_6 : group8 4 6 = true := by decide +kernel
private theorem cert8_4_7 : group8 4 7 = true := by decide +kernel
private theorem cert8_4_8 : group8 4 8 = true := by decide +kernel

private theorem cert8_5_0 : group8 5 0 = true := by decide +kernel
private theorem cert8_5_1 : group8 5 1 = true := by decide +kernel
private theorem cert8_5_2 : group8 5 2 = true := by decide +kernel
private theorem cert8_5_3 : group8 5 3 = true := by decide +kernel
private theorem cert8_5_4 : group8 5 4 = true := by decide +kernel
private theorem cert8_5_5 : group8 5 5 = true := by decide +kernel
private theorem cert8_5_6 : group8 5 6 = true := by decide +kernel
private theorem cert8_5_7 : group8 5 7 = true := by decide +kernel
private theorem cert8_5_8 : group8 5 8 = true := by decide +kernel

private theorem group8_pass_1 (k : ℕ) (hk : k ≤ 8) : group8 1 k = true := by
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert8_1_0
  · exact cert8_1_1
  · exact cert8_1_2
  · exact cert8_1_3
  · exact cert8_1_4
  · exact cert8_1_5
  · exact cert8_1_6
  · exact cert8_1_7
  · exact cert8_1_8

private theorem group8_pass_2 (k : ℕ) (hk : k ≤ 8) : group8 2 k = true := by
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert8_2_0
  · exact cert8_2_1
  · exact cert8_2_2
  · exact cert8_2_3
  · exact cert8_2_4
  · exact cert8_2_5
  · exact cert8_2_6
  · exact cert8_2_7
  · exact cert8_2_8

private theorem group8_pass_3 (k : ℕ) (hk : k ≤ 8) : group8 3 k = true := by
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert8_3_0
  · exact cert8_3_1
  · exact cert8_3_2
  · exact cert8_3_3
  · exact cert8_3_4
  · exact cert8_3_5
  · exact cert8_3_6
  · exact cert8_3_7
  · exact cert8_3_8

private theorem group8_pass_4 (k : ℕ) (hk : k ≤ 8) : group8 4 k = true := by
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert8_4_0
  · exact cert8_4_1
  · exact cert8_4_2
  · exact cert8_4_3
  · exact cert8_4_4
  · exact cert8_4_5
  · exact cert8_4_6
  · exact cert8_4_7
  · exact cert8_4_8

private theorem group8_pass_5 (k : ℕ) (hk : k ≤ 8) : group8 5 k = true := by
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert8_5_0
  · exact cert8_5_1
  · exact cert8_5_2
  · exact cert8_5_3
  · exact cert8_5_4
  · exact cert8_5_5
  · exact cert8_5_6
  · exact cert8_5_7
  · exact cert8_5_8

private theorem group8_pass (p k : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 5) (hk : k ≤ 8) :
    group8 p k = true := by
  have cases_p : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases cases_p with rfl | rfl | rfl | rfl | rfl
  · exact group8_pass_1 k hk
  · exact group8_pass_2 k hk
  · exact group8_pass_3 k hk
  · exact group8_pass_4 k hk
  · exact group8_pass_5 k hk

private theorem extract8 {p k m : ℕ} {z : RootProfile}
    (hp : 1 ≤ p) (hp' : p ≤ 5) (hk : k ≤ 8) (hi : m ≤ 72) (hm : m ≤ 68+p-k)
    (v : ValidProfile 8 p k m z) (hok : okBool 8 k m z = true) :
    test8 p k m z = true := by
  have lo : 58 ≤ m := by
    have h := v.joint (by decide)
    rw [v.len, v.degrees, v.residual] at h
    have hf := v.flip
    have hg := v.twoStep
    simp only [show 19 - 8 = 11 by decide, show 8 - 1 = 7 by decide] at h hf hg
    omega
  have run := List.all_eq_true.mp (group8_pass p k hp hp' hk) (m-58)
    (List.mem_range.mpr (by omega))
  simp only [show 58 + (m-58) = m by omega, Nat.ble_eq.mpr hm, Bool.not_true, Bool.false_or] at run
  exact genCheck_sound (by decide) v hok run

theorem d8_min_r8_ge_three {p k m : ℕ} {z : RootProfile}
    (hp : 1 ≤ p) (hp' : p ≤ 5) (hk : k ≤ 8) (hi : m ≤ 72) (hm : m ≤ 68+p-k)
    (v : ValidProfile 8 p k m z) (hok : okBool 8 k m z = true) :
    ∀ x ∈ z, x.1 = 8 → 3 ≤ x.2 := by
  intro x hx hd
  have h := (Bool.and_eq_true_iff.mp (extract8 hp hp' hk hi hm v hok)).1
  exact Nat.ble_eq.mp (List.all_eq_true.mp h x.2
    (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, Nat.beq_eq.mpr hd⟩, rfl⟩))

private theorem local8_pass {p k m : ℕ} {z : RootProfile}
    (h : LocalFilter8 p k m z) : local8 p k m z = true := by
  obtain ⟨hg, n, hn, hn', hc, hr, hd, hu, h4, a, ha, hs, hb⟩ := h
  simp only [local8, base8, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    List.mem_range, Nat.ble_eq, Nat.beq_eq, List.all_eq_true]
  exact ⟨⟨by omega, hg⟩, n, by omega, ⟨hn, ⟨⟨⟨hc, hr⟩, hd⟩, hu⟩, h4⟩, a, by omega, hs, hb⟩

theorem d8_local_filter_classified {p k m : ℕ} {z : RootProfile}
    (hp : 1 ≤ p) (hp' : p ≤ 5) (hk : k ≤ 8) (hi : m ≤ 72) (hm : m ≤ 68+p-k)
    (v : ValidProfile 8 p k m z) (hok : okBool 8 k m z = true)
    (lo : 17+8*(p+1) ≤ m) (h : LocalFilter8 p k m z) : (m,k,z) ∈ surv8Profiles p := by
  have h' := (Bool.and_eq_true_iff.mp (extract8 hp hp' hk hi hm v hok)).2
  simpa only [Nat.ble_eq.mpr lo, local8_pass h, Bool.not_true, Bool.false_or,
    List.contains_iff_mem] using h'

/- In (50), the capacity bound cannot be omitted for u = 0. At n = 7
this profile passes the other local tests but requires at least eight
active vertices among seven. -/
theorem capacity_bound_necessary_at_u_zero :
    ∃ z : RootProfile, ValidProfile 8 3 2 67 z ∧ okBool 8 2 67 z = true ∧
      17 ≤ greedyL (low8 z) ∧ count7 (low8 z) = 7 ∧
      capL 3 (low8 z) + 7 < (high8 z).sum ∧ (67,2,z) ∉ surv8Profiles 3 := by
  refine ⟨[(8,3),(8,3),(8,4),(7,3),(7,3),(7,4),(7,4),(7,4),(7,4),(7,4),(5,2)], ?_, ?_⟩
  · constructor
    · unfold drLE
      decide
    all_goals decide
  · decide +kernel

/-! ## Global consistency across the eight-degree roots -/

/-- A row witnessing the entry u of the global list. The local tests already
proved for survivors need not all be repeated here. -/
def Matches8 (p m n : ℕ) (U : List ℕ) (u k : ℕ) (z : RootProfile) : Prop :=
  let H := high8 z
  let L := low8 z
  (m,k,z) ∈ surv8Profiles p ∧ u = n - count7 L ∧
  8-u ≤ 73+k-m ∧ 5*u ≤ m-17-8*(p+1) ∧ (u = 0 ∨ 2 ≤ H.count 4) ∧
  H.sum ≤ capL p L + (U.sum-u) ∧
  (0 < u → 2 + (if u ≤ 2 then 1 else 0) ≤ U.countP (fun w => Nat.ble w 2) ∧
    checkBBool p k H L (U.sum-u) = true)

private def matches8Bool (p m n : ℕ) (U : List ℕ) (u : ℕ)
    (row : ℕ × ℕ × RootProfile) : Bool :=
  let k := row.2.1
  let H := high8 row.2.2
  let L := low8 row.2.2
  Nat.beq m row.1 && Nat.beq u (n-count7 L) &&
  Nat.ble (8-u) (73+k-m) && Nat.ble (5*u) (m-17-8*(p+1)) &&
  (Nat.beq u 0 || Nat.ble 2 (H.count 4)) &&
  Nat.ble H.sum (capL p L + (U.sum-u)) &&
  (Nat.beq u 0 || (Nat.ble (2 + (bif Nat.ble u 2 then 1 else 0))
    (U.countP fun w => Nat.ble w 2) && checkBBool p k H L (U.sum-u)))

private theorem match_pass {p m n u k : ℕ} {U : List ℕ} {z : RootProfile}
    (h : Matches8 p m n U u k z) : matches8Bool p m n U u (m,k,z) = true := by
  obtain ⟨_, he, hd, hu, h4, hs, hb⟩ := h
  simp only [matches8Bool, Bool.and_eq_true, Bool.or_eq_true, Bool.cond_eq_ite,
    Nat.beq_eq, Nat.ble_eq]
  refine ⟨⟨⟨⟨⟨⟨trivial, he⟩, hd⟩, hu⟩, h4⟩, hs⟩, ?_⟩
  exact (Nat.eq_zero_or_pos u).imp_right hb

private def values8 (p m n : ℕ) : List ℕ :=
  (((surv8Profiles p).filter fun row => Nat.beq m row.1).map
    fun row => n - count7 (low8 row.2.2)).eraseDups

/-- All nonincreasing lists over the small set of possible u values. -/
private def descendingLists (pool : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | t+1 => (descendingLists pool t).flatMap fun tail =>
    (pool.filter fun u => tail.all fun v => Nat.ble v u).map fun u => u :: tail

private theorem descending_complete {pool U : List ℕ}
    (hs : U.Pairwise (· ≥ ·)) (h : ∀ u ∈ U, u ∈ pool) :
    U ∈ descendingLists pool U.length := by
  induction U with
  | nil => simp [descendingLists]
  | cons u U ih =>
    obtain ⟨hu, ht⟩ := List.pairwise_cons.mp hs
    rw [List.length_cons, descendingLists]
    exact List.mem_flatMap.mpr ⟨U, ih ht (fun v hv => h v (List.mem_cons_of_mem _ hv)),
      List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨h u (by simp),
        List.all_eq_true.mpr fun v hv => Nat.ble_eq.mpr (hu v hv)⟩, rfl⟩⟩

def globalCost8 (n : ℕ) (U : List ℕ) : ℕ :=
  let t := min (n-U.sum) 4
  7*t - t^2/2

private def testGlobal8 (p m n : ℕ) (U : List ℕ) : Bool :=
  !(Nat.ble U.sum n && Nat.ble (globalCost8 n U) (m-17-8*(p+1)) &&
    U.all (fun u => (surv8Profiles p).any (matches8Bool p m n U u))) ||
  (Nat.beq p 3 && Nat.beq m 67 && Nat.beq n 7 && U == [3,3,0,0])

def verify8 (p : ℕ) : Bool :=
  ((surv8Profiles p).map Prod.fst).eraseDups.all fun m =>
    (List.range (20-(p+1)+1)).all fun n =>
      !Nat.ble (2*m-120-2*(p+1)) n ||
      (descendingLists (values8 p m n) (p+1)).all (testGlobal8 p m n)

private theorem verify8_pass (p : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 5) : verify8 p = true := by
  have cases_p : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases cases_p with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def finalShape8 (u k : ℕ) (z : RootProfile) : Prop :=
  (u = 0 → k = 3 ∧ high8 z = [3,3,3]) ∧
  (u = 3 → k = 0 ∧ high8 z = [3,4,4])

private def checkShape8 (u : ℕ) (row : ℕ × ℕ × RootProfile) : Bool :=
  !matches8Bool 3 67 7 [3,3,0,0] u row ||
    ((!Nat.beq u 0 || (Nat.beq row.2.1 3 && high8 row.2.2 == [3,3,3])) &&
     (!Nat.beq u 3 || (Nat.beq row.2.1 0 && high8 row.2.2 == [3,4,4])))

private theorem d8_final_shape {u k : ℕ} {z : RootProfile}
    (h : Matches8 3 67 7 [3,3,0,0] u k z) : finalShape8 u k z := by
  constructor
  · intro hu
    subst u
    have cert : (surv8Profiles 3).all (checkShape8 0) = true := by decide +kernel
    have r := List.all_eq_true.mp cert (67,k,z) h.1
    simp [checkShape8, match_pass h, Nat.beq_eq] at r
    exact r.1
  · intro hu
    subst u
    have cert : (surv8Profiles 3).all (checkShape8 3) = true := by decide +kernel
    have r := List.all_eq_true.mp cert (67,k,z) h.1
    simp [checkShape8, match_pass h, Nat.beq_eq] at r
    exact r.2

theorem d8_global_verify {p m n : ℕ} {U : List ℕ}
    (hp : 1 ≤ p) (hp' : p ≤ 5)
    (hn : 2*m-120-2*(p+1) ≤ n) (hn' : n ≤ 20-(p+1))
    (hs : U.Pairwise (· ≥ ·)) (hl : U.length = p+1) (ht : U.sum ≤ n)
    (hc : globalCost8 n U ≤ m-17-8*(p+1))
    (hw : ∀ u ∈ U, ∃ k z, Matches8 p m n U u k z) :
    p = 3 ∧ m = 67 ∧ n = 7 ∧ U = [3,3,0,0] ∧
    ∀ u k z, Matches8 p m n U u k z → finalShape8 u k z := by
  have hm : m ∈ ((surv8Profiles p).map Prod.fst).eraseDups := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil U (show U ≠ [] by
      intro e
      simp [e] at hl)
    obtain ⟨k,z,h⟩ := hw u hu
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(m,k,z), h.1, rfl⟩)
  have hv : ∀ u ∈ U, u ∈ values8 p m n := by
    intro u hu
    obtain ⟨k,z,h⟩ := hw u hu
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(m,k,z),
      List.mem_filter.mpr ⟨h.1, Nat.beq_eq.mpr rfl⟩, h.2.1.symm⟩)
  have hd := descending_complete hs hv
  rw [hl] at hd
  have pass := List.all_eq_true.mp (List.all_eq_true.mp (verify8_pass p hp hp') m hm) n
    (List.mem_range.mpr (by omega))
  rw [Nat.ble_eq.mpr hn, Bool.not_true, Bool.false_or] at pass
  have h := List.all_eq_true.mp pass U hd
  have hall : (U.all fun u => (surv8Profiles p).any (matches8Bool p m n U u)) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    obtain ⟨k,z,hz⟩ := hw u hu
    exact List.any_eq_true.mpr ⟨(m,k,z), hz.1, match_pass hz⟩
  simp only [testGlobal8, Nat.ble_eq.mpr ht, Nat.ble_eq.mpr hc, hall, Bool.true_and,
    Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => d8_final_shape⟩

end Erdos23
