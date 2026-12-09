/-
  Resolution of Remark 4.10 of arXiv:2612.02285 (Rodaro & Venturi, Dec 2026):
  "We do not know whether a quasi-simple automaton can have simple algebra;
   the automata of Example 6.5 do not."

  Main Theorem (`no_quasisimple_with_simple_algebra`):
  No quasi-simple synchronizing automaton can have a simple synchronized algebra
  R_K(A) ≅ M_d(K) over any field K of characteristic 0 (in particular K = C).

  More precisely (`no_monolith_of_non_simple_simple_algebra`):
  Every non-simple synchronizing automaton with simple synchronized algebra
  has two nontrivial proper congruences with trivial intersection, hence has
  no monolith. We also construct a concrete 5-state non-simple synchronizing
  automaton with R_K(A) ≅ M_2(K) showing the result is sharp and non-vacuous.

  100% standalone Init-only Lean 4 (v4.36.0), zero external imports.
-/

namespace CernyNoQuasiSimpleSimpleAlg

/-! ## Section 1: Commutative Rings, Characteristic-0 Fields, and Finite Sums -/

class CRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

class Field0 (K : Type u) extends CRing K where
  inv : K → K
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  char_zero : ∀ n : Nat, n ≠ 0 →
    (Nat.rec zero (fun _ acc => add acc one) n) ≠ zero

namespace CRing

variable {R : Type u} [CRing R]

def sub (a b : R) : R := add a (neg b)

def natCast : Nat → R
  | 0 => zero
  | n + 1 => add (natCast n) one

def intCast : Int → R
  | Int.ofNat n => natCast n
  | Int.negSucc n => neg (natCast (n + 1))

def pow (a : R) : Nat → R
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_neg (a : R) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_zero : neg (zero : R) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (neg a), add_comm b (neg a), add_assoc (neg a) b (neg b),
      add_right_neg, add_zero, add_right_neg]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_one_mul (a : R) : mul (neg one) a = neg a := by
  rw [neg_mul, one_mul]

theorem sub_self (a : R) : sub a a = zero := add_right_neg a

theorem sub_zero (a : R) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : R) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem sub_eq_zero {a b : R} : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => add x b) h
    unfold sub at h1
    rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem natCast_add (m n : Nat) : natCast (R := R) (m + n) = add (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, add_zero]
  | succ n ih =>
    rw [Nat.add_succ, natCast, ih, natCast, add_assoc]

theorem natCast_mul (m n : Nat) : natCast (R := R) (m * n) = mul (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast, left_distrib, mul_one]

theorem intCast_ofNat (n : Nat) : intCast (R := R) (Int.ofNat n) = natCast n := rfl

theorem intCast_neg (a : Int) : intCast (R := R) (-a) = neg (intCast a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ n => rfl
  | negSucc n =>
    show natCast (n + 1) = neg (neg (natCast (n + 1)))
    exact (neg_neg _).symm

theorem intCast_add (a b : Int) : intCast (R := R) (a + b) = add (intCast a) (intCast b) := by
  have sub_nat : ∀ m n : Nat, intCast (R := R) ((m : Int) - (n : Int)) = sub (natCast m) (natCast n) := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have h1 : ((n + k : Nat) : Int) - (n : Int) = (k : Int) := by omega
      rw [h1]
      change natCast k = sub (natCast (n + k)) (natCast n)
      rw [natCast_add]
      unfold sub
      rw [add_comm (natCast n) (natCast k), add_assoc, add_right_neg, add_zero]
    · have hlt : m < n := Nat.lt_of_not_le h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have h1 : ((m : Int) - ((m + 1 + k : Nat) : Int)) = Int.negSucc k := by omega
      rw [h1]
      show neg (natCast (k + 1)) = sub (natCast m) (natCast (m + 1 + k))
      have h2 : m + 1 + k = m + (k + 1) := by omega
      rw [h2]
      unfold sub
      rw [natCast_add m (k + 1), neg_add, ← add_assoc, add_right_neg, zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natCast_add m n
    | negSucc n =>
      have h : (Int.ofNat m) + (Int.negSucc n) = ((m : Int) - ((n + 1 : Nat) : Int)) := by
        change (m : Int) + (-(n + 1 : Int)) = _; omega
      rw [h, sub_nat]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m) + (Int.ofNat n) = ((n : Int) - ((m + 1 : Nat) : Int)) := by
        change (-(m + 1 : Int)) + (n : Int) = _; omega
      rw [h, sub_nat]; unfold sub; rw [add_comm]; rfl
    | negSucc n =>
      have h : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by
        change (-(m + 1 : Int)) + (-(n + 1 : Int)) = -((m + n + 1 : Nat) + 1 : Int); omega
      rw [h]
      show neg (natCast (m + n + 2)) = add (neg (natCast (m + 1))) (neg (natCast (n + 1)))
      have h2 : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [h2, natCast_add, neg_add]

theorem intCast_mul (a b : Int) : intCast (R := R) (a * b) = mul (intCast a) (intCast b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natCast_mul m n
    | negSucc n =>
      have h : (Int.ofNat m) * (Int.negSucc n) = -(((m * (n + 1) : Nat) : Int)) := by
        change (m : Int) * (-((n + 1 : Nat) : Int)) = _
        rw [Int.mul_neg, Int.natCast_mul]
      rw [h, intCast_neg]
      change neg (natCast (m * (n + 1))) = mul (natCast m) (neg (natCast (n + 1)))
      rw [natCast_mul, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m) * (Int.ofNat n) = -((((m + 1) * n : Nat) : Int)) := by
        change (-((m + 1 : Nat) : Int)) * (n : Int) = _
        rw [Int.neg_mul, Int.natCast_mul]
      rw [h, intCast_neg]
      change neg (natCast ((m + 1) * n)) = mul (neg (natCast (m + 1))) (natCast n)
      rw [natCast_mul, neg_mul]
    | negSucc n =>
      have h : (Int.negSucc m) * (Int.negSucc n) = (((m + 1) * (n + 1) : Nat) : Int) := by
        change (-((m + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) = _
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [h]
      change natCast ((m + 1) * (n + 1)) = mul (neg (natCast (m + 1))) (neg (natCast (n + 1)))
      rw [natCast_mul, neg_mul, mul_neg, neg_neg]

/-! Finite sums over `Fin n` -/

def finSum {n : Nat} (f : Fin n → R) : R :=
  match n with
  | 0 => zero
  | m + 1 => add (finSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m))

theorem finSum_zero {n : Nat} : finSum (n := n) (fun _ => (zero : R)) = zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih, add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => add (f i) (g i)) = add (finSum f) (finSum g) := by
  induction n with
  | zero => simp [finSum, add_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    rw [add_assoc, ← add_assoc (finSum (fun i : Fin m => g i.castSucc)),
        add_comm (finSum (fun i : Fin m => g i.castSucc)) (f (Fin.last m)),
        add_assoc (f (Fin.last m)), ← add_assoc]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    mul c (finSum f) = finSum (fun i => mul c (f i)) := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ m ih =>
    simp only [finSum]
    rw [left_distrib, ih]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    mul (finSum f) c = finSum (fun i => mul (f i) c) := by
  rw [mul_comm, finSum_mul_left]
  congr 1; funext i; exact mul_comm _ _

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  congr 1; funext i; exact h i

theorem finSum_single {n : Nat} (k : Fin n) (v : R) :
    finSum (fun i : Fin n => if i = k then v else zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have h1 : finSum (fun i : Fin m => if i.castSucc = Fin.last m then v else zero) = zero := by
        rw [finSum_congr (g := fun _ => zero) (fun i => by
          have : i.castSucc ≠ Fin.last m := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          exact if_neg this)]
        exact finSum_zero
      rw [h1, zero_add]; simp
    · have hlt : k.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h => hk (Fin.ext h))
      let k' : Fin m := ⟨k.val, hlt⟩
      have hk' : k'.castSucc = k := Fin.ext rfl
      have hlast : Fin.last m ≠ k := Ne.symm hk
      simp only [hlast, ite_false, add_zero]
      have hcongr : ∀ i : Fin m, (if i.castSucc = k then v else zero) = (if i = k' then v else zero) := by
        intro i
        by_cases hi : i = k'
        · subst hi; simp [hk']
        · have : i.castSucc ≠ k := by
            intro h; apply hi; apply Fin.ext
            have hv := congrArg Fin.val h
            exact hv
          simp [hi, this]
      rw [finSum_congr hcongr, ih k']

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_add_split {a b : Nat} (f : Fin (a + b) → R) :
    finSum f = add (finSum (fun i : Fin a => f ⟨i.val, by omega⟩))
                   (finSum (fun j : Fin b => f ⟨a + j.val, by omega⟩)) := by
  induction b with
  | zero => simp [finSum, add_zero]
  | succ b ih =>
    change add (finSum (fun i : Fin (a + b) => f i.castSucc)) (f (Fin.last (a + b))) = _
    rw [ih (fun i => f i.castSucc), add_assoc]; rfl

end CRing

namespace Field0

variable {K : Type u} [Field0 K]

theorem natCast_ne_zero {n : Nat} (h : n ≠ 0) : CRing.natCast (R := K) n ≠ CRing.zero := by
  have heq : ∀ m : Nat, CRing.natCast (R := K) m = Nat.rec CRing.zero (fun _ acc => CRing.add acc CRing.one) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp only [CRing.natCast, ih]
  rw [heq n]
  exact Field0.char_zero n h

theorem mul_left_cancel {a b c : K} (ha : a ≠ CRing.zero) (h : CRing.mul a b = CRing.mul a c) : b = c := by
  have h1 := congrArg (CRing.mul (inv a)) h
  rw [← CRing.mul_assoc, ← CRing.mul_assoc, CRing.mul_comm (inv a) a,
      mul_inv_cancel a ha, CRing.one_mul, CRing.one_mul] at h1
  exact h1

theorem mul_eq_zero {a b : K} (h : CRing.mul a b = CRing.zero) : a = CRing.zero ∨ b = CRing.zero := by
  by_cases ha : a = CRing.zero
  · exact Or.inl ha
  · right
    apply mul_left_cancel ha
    rw [h, CRing.mul_zero]

theorem intCast_injective {a b : Int} (h : CRing.intCast (R := K) a = CRing.intCast b) : a = b := by
  have hdiff : CRing.intCast (R := K) (a - b) = CRing.zero := by
    have : a - b = a + (-b) := Int.sub_eq_add_neg
    rw [this, CRing.intCast_add, CRing.intCast_neg, h, CRing.add_right_neg]
  cases hc : a - b with
  | ofNat n =>
    rw [hc] at hdiff
    cases n with
    | zero =>
      have : a - b = 0 := hc
      omega
    | succ m => exact False.elim (natCast_ne_zero (Nat.succ_ne_zero m) hdiff)
  | negSucc n =>
    rw [hc] at hdiff
    have h2 : CRing.natCast (R := K) (n + 1) = CRing.zero := by
      have h3 : CRing.neg (CRing.natCast (R := K) (n + 1)) = CRing.zero := hdiff
      have := congrArg CRing.neg h3
      rw [CRing.neg_neg, CRing.neg_zero] at this
      exact this
    exact False.elim (natCast_ne_zero (Nat.succ_ne_zero n) h2)

end Field0

/-! ## Section 2: Polynomials over a Commutative Ring and k-th Root Integrality -/

/-- Polynomials represented as functions `Nat → R` (finite support tracked by degree bounds). -/
structure Poly (R : Type u) where
  coeff : Nat → R

namespace Poly

variable {R : Type u} [CRing R]

def zero : Poly R := ⟨fun _ => CRing.zero⟩
def one : Poly R := ⟨fun n => if n = 0 then CRing.one else CRing.zero⟩
def const (c : R) : Poly R := ⟨fun n => if n = 0 then c else CRing.zero⟩
def X : Poly R := ⟨fun n => if n = 1 then CRing.one else CRing.zero⟩

def add (p q : Poly R) : Poly R := ⟨fun n => CRing.add (p.coeff n) (q.coeff n)⟩
def neg (p : Poly R) : Poly R := ⟨fun n => CRing.neg (p.coeff n)⟩

def mul (p q : Poly R) : Poly R :=
  ⟨fun n => CRing.finSum (n := n + 1) (fun i => CRing.mul (p.coeff i.val) (q.coeff (n - i.val)))⟩

theorem ext {p q : Poly R} (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q; congr; funext n; exact h n

theorem add_assoc (p q r : Poly R) : add (add p q) r = add p (add q r) :=
  ext fun n => CRing.add_assoc _ _ _

theorem zero_add (p : Poly R) : add zero p = p :=
  ext fun n => CRing.zero_add _

theorem add_comm (p q : Poly R) : add p q = add q p :=
  ext fun n => CRing.add_comm _ _

theorem add_left_neg (p : Poly R) : add (neg p) p = zero :=
  ext fun n => CRing.add_left_neg _

theorem one_mul (p : Poly R) : mul one p = p := by
  apply ext; intro n
  simp only [mul, one]
  have h : (fun i : Fin (n + 1) => CRing.mul (if i.val = 0 then CRing.one else CRing.zero) (p.coeff (n - i.val)))
         = (fun i : Fin (n + 1) => if i = ⟨0, Nat.zero_lt_succ n⟩ then p.coeff n else CRing.zero) := by
    funext i
    by_cases hi : i.val = 0
    · have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      rw [if_pos hi, CRing.one_mul, if_pos this, hi, Nat.sub_zero]
    · have : i ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => hi (congrArg Fin.val h)
      rw [if_neg hi, CRing.zero_mul, if_neg this]
  rw [h, CRing.finSum_single]

theorem mul_comm (p q : Poly R) : mul p q = mul q p := by
  apply ext; intro n
  simp only [mul]
  suffices ∀ (m : Nat) (f : Fin (m + 1) → R),
      CRing.finSum f = CRing.finSum (fun i : Fin (m + 1) => f ⟨m - i.val, by omega⟩) by
    rw [this n]
    apply CRing.finSum_congr; intro i
    have hsub : n - (n - i.val) = i.val := by omega
    rw [hsub, CRing.mul_comm]
  intro m f
  induction m with
  | zero =>
    simp [CRing.finSum]
  | succ m ih =>
    have hsplit_first : ∀ (k : Nat) (g : Fin (k + 1) → R),
        CRing.finSum g = CRing.add (g ⟨0, Nat.zero_lt_succ k⟩)
          (CRing.finSum (fun i : Fin k => g i.succ)) := by
      intro k g
      induction k with
      | zero => simp [CRing.finSum, CRing.zero_add, CRing.add_zero]
      | succ k ihk =>
        change CRing.add (CRing.finSum (fun i : Fin (k + 1) => g i.castSucc)) (g (Fin.last (k + 1))) = _
        rw [ihk (fun i : Fin (k + 1) => g i.castSucc)]
        rw [CRing.add_assoc]; rfl
    rw [CRing.finSum, hsplit_first (m + 1) (fun i => f ⟨m + 1 - i.val, by omega⟩)]
    rw [CRing.add_comm (f ⟨m + 1 - (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)).val, by omega⟩)]
    congr 1
    rw [ih (fun i : Fin (m + 1) => f i.castSucc)]
    apply CRing.finSum_congr; intro i
    have hv : (⟨m - i.val, by omega⟩ : Fin (m + 1)).castSucc = (⟨m + 1 - i.succ.val, by omega⟩ : Fin (m + 2)) := by
      apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hv]

theorem left_distrib (p q r : Poly R) : mul p (add q r) = add (mul p q) (mul p r) := by
  apply ext; intro n
  simp only [mul, add]
  rw [← CRing.finSum_add]
  apply CRing.finSum_congr; intro i
  exact CRing.left_distrib _ _ _

theorem mul_assoc (p q r : Poly R) : mul (mul p q) r = mul p (mul q r) := by
  apply ext; intro n
  simp only [mul]
  -- Both sides equal ∑_{a+b+c=n} p[a] * q[b] * r[c]
  -- Prove by showing both equal ∑_{a ≤ n} p[a] * (∑_{b ≤ n-a} q[b] * r[n-a-b])
  have hlhs : CRing.finSum (n := n + 1) (fun j =>
        CRing.mul (CRing.finSum (n := j.val + 1) (fun i => CRing.mul (p.coeff i.val) (q.coeff (j.val - i.val))))
                  (r.coeff (n - j.val)))
      = CRing.finSum (n := n + 1) (fun i =>
        CRing.finSum (n := n + 1) (fun j =>
          if h : i.val ≤ j.val then
            CRing.mul (CRing.mul (p.coeff i.val) (q.coeff (j.val - i.val))) (r.coeff (n - j.val))
          else CRing.zero)) := by
    rw [CRing.finSum_comm]
    apply CRing.finSum_congr; intro j
    rw [CRing.finSum_mul_right]
    have hpad : ∀ (k len : Nat) (hkle : k ≤ len) (g : Nat → R),
        CRing.finSum (n := k) (fun i => g i.val)
        = CRing.finSum (n := len) (fun i => if i.val < k then g i.val else CRing.zero) := by
      intro k len hkle g
      induction len with
      | zero =>
        have hk : k = 0 := Nat.eq_zero_of_le_zero hkle
        subst hk; rfl
      | succ len ih =>
        by_cases hlt : k ≤ len
        · rw [ih hlt]
          have hnot : ¬ (len < k) := by omega
          simp only [CRing.finSum, Fin.val_last, hnot, ite_false, CRing.add_zero]; rfl
        · have hk : k = len + 1 := by omega
          subst hk
          simp only [CRing.finSum, Fin.val_last, Nat.lt_succ_self, ite_true]
          congr 1
          apply CRing.finSum_congr; intro i
          have hi2 : i.castSucc.val < len + 1 := Nat.lt_succ_of_lt i.isLt
          simp only [hi2, ite_true]
    rw [hpad (j.val + 1) (n + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
          (fun iv => CRing.mul (CRing.mul (p.coeff iv) (q.coeff (j.val - iv))) (r.coeff (n - j.val)))]
    apply CRing.finSum_congr; intro i
    have hiff : (i.val < j.val + 1) ↔ (i.val ≤ j.val) := Nat.lt_succ_iff
    by_cases h : i.val ≤ j.val
    · simp [h, hiff.mpr h]
    · have h2 : ¬ (i.val < j.val + 1) := fun hx => h (hiff.mp hx)
      simp [h, h2]
  rw [hlhs]
  apply CRing.finSum_congr; intro i
  rw [CRing.finSum_mul_left]
  -- Compare ∑_{j=0}^n (if i ≤ j then p[i]*q[j-i]*r[n-j] else 0) with ∑_{b=0}^{n-i} p[i]*(q[b]*r[n-i-b])
  have hshift : ∀ (a len : Nat) (hale : a ≤ len) (g : Nat → R),
      CRing.finSum (n := len + 1) (fun j => if a ≤ j.val then g (j.val - a) else CRing.zero)
      = CRing.finSum (n := len - a + 1) (fun b => g b.val) := by
    intro a len hale g
    induction len with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hale
      subst ha; simp [CRing.finSum]
    | succ len ih =>
      by_cases h : a ≤ len
      · have hlast : a ≤ len + 1 := by omega
        have heq_len : len + 1 - a = len - a + 1 := by omega
        have hstep : CRing.finSum (n := len + 1 - a + 1) (fun b => g b.val)
            = CRing.add (CRing.finSum (n := len - a + 1) (fun b => g b.val)) (g (len + 1 - a)) := by
          have hsub_fin : ∀ (t1 t2 : Nat) (ht : t1 = t2),
              CRing.finSum (n := t1) (fun b => g b.val) = CRing.finSum (n := t2) (fun b => g b.val) := by
            intro t1 t2 ht; subst ht; rfl
          rw [hsub_fin (len + 1 - a + 1) ((len - a + 1) + 1) (by omega)]
          simp only [CRing.finSum, Fin.val_last, heq_len]; rfl
        rw [hstep, ← ih h]
        simp only [CRing.finSum, Fin.val_last, hlast, ite_true]; rfl
      · have ha : a = len + 1 := by omega
        subst ha
        have hsub : len + 1 - (len + 1) = 0 := Nat.sub_self _
        have hzero : CRing.finSum (n := len + 1) (fun j => if len + 1 ≤ j.val then g (j.val - (len + 1)) else CRing.zero) = CRing.zero := by
          rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun j => by
            have : ¬ (len + 1 ≤ j.val) := Nat.not_le_of_gt j.isLt
            exact ite_eq_right (fun h => False.elim (this h)))]
          exact CRing.finSum_zero
        have h1 : CRing.finSum (n := len + 1 + 1) (fun j => if len + 1 ≤ j.val then g (j.val - (len + 1)) else CRing.zero)
            = g 0 := by
          change CRing.add (CRing.finSum (n := len + 1) (fun j => if len + 1 ≤ j.val then g (j.val - (len + 1)) else CRing.zero))
            (if len + 1 ≤ len + 1 then g (len + 1 - (len + 1)) else CRing.zero) = g 0
          rw [hzero, CRing.zero_add]
          simp only [Nat.le_refl, ite_true, hsub]
        have h2 : CRing.finSum (n := len + 1 - (len + 1) + 1) (fun b => g b.val) = g 0 := by
          have hs : ∀ (t : Nat) (ht : t = 0), CRing.finSum (n := t + 1) (fun b => g b.val) = g 0 := by
            intro t ht; subst ht; simp [CRing.finSum, CRing.zero_add]
          exact hs _ hsub
        rw [h1, h2]
  have hrw := hshift i.val n (Nat.le_of_lt_succ i.isLt)
    (fun b => CRing.mul (p.coeff i.val) (CRing.mul (q.coeff b) (r.coeff (n - i.val - b))))
  rw [← hrw]
  apply CRing.finSum_congr; intro j
  by_cases h : i.val ≤ j.val
  · simp only [h, dite_true, ite_true]
    have hsub : n - i.val - (j.val - i.val) = n - j.val := by omega
    rw [hsub, CRing.mul_assoc]
  · simp only [h, dite_false, ite_false]

instance instCRing : CRing (Poly R) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := add_left_neg
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := left_distrib

/-- Degree bound: all coefficients above `d` vanish. -/
def DegLe (p : Poly R) (d : Nat) : Prop :=
  ∀ n, d < n → p.coeff n = CRing.zero

theorem degLe_mul {p q : Poly R} {dp dq : Nat} (hp : DegLe p dp) (hq : DegLe q dq) :
    DegLe (mul p q) (dp + dq) := by
  intro n hn
  simp only [mul]
  rw [CRing.finSum_congr (fun i => by
    by_cases hi : dp < i.val
    · rw [hp i.val hi, CRing.zero_mul]
    · have hq' : dq < n - i.val := by omega
      rw [hq (n - i.val) hq', CRing.mul_zero])]
  exact CRing.finSum_zero

theorem degLe_pow {p : Poly R} {d : Nat} (hp : DegLe p d) (k : Nat) :
    DegLe (CRing.pow p k) (k * d) := by
  induction k with
  | zero =>
    intro n hn
    simp only [CRing.pow, CRing.one, one]
    have : n ≠ 0 := by omega
    simp [this]
  | succ k ih =>
    have hmul := degLe_mul ih hp
    have heq : k * d + d = (k + 1) * d := by rw [Nat.succ_mul]
    rw [heq] at hmul
    exact hmul

theorem coeff_pow_top {p : Poly R} {d : Nat} (hp : DegLe p d) (k : Nat) :
    (CRing.pow p k).coeff (k * d) = CRing.pow (p.coeff d) k := by
  induction k with
  | zero => simp [CRing.pow, CRing.one, one]
  | succ k ih =>
    show (mul (CRing.pow p k) p).coeff ((k + 1) * d) = CRing.mul (CRing.pow (p.coeff d) k) (p.coeff d)
    simp only [mul]
    have hsingle : ∀ i : Fin ((k + 1) * d + 1),
        CRing.mul ((CRing.pow p k).coeff i.val) (p.coeff ((k + 1) * d - i.val))
        = if i = ⟨k * d, by rw [Nat.succ_mul]; omega⟩
          then CRing.mul (CRing.pow (p.coeff d) k) (p.coeff d) else CRing.zero := by
      intro i
      have hmul_eq : (k + 1) * d = k * d + d := Nat.succ_mul k d
      by_cases hi : i.val = k * d
      · have hfin : i = ⟨k * d, by omega⟩ := Fin.ext hi
        have hsub : (k + 1) * d - k * d = d := by omega
        simp only [hfin, ite_true, hsub, ih]
      · have hne : i ≠ ⟨k * d, by omega⟩ := fun h => hi (congrArg Fin.val h)
        simp only [hne, ite_false]
        by_cases hgt : k * d < i.val
        · rw [degLe_pow hp k i.val hgt, CRing.zero_mul]
        · have hgt2 : d < (k + 1) * d - i.val := by omega
          rw [hp _ hgt2, CRing.mul_zero]
    rw [CRing.finSum_congr hsingle, CRing.finSum_single]

end Poly

/-! ## Section 2B: k-th Root Integrality Lemma (Gauss's Lemma) -/

section KthRootIntegrality

variable {K : Type u} [Field0 K]

def IsInt (x : K) : Prop := ∃ a : Int, x = CRing.intCast a
def IsRat (x : K) : Prop := ∃ (a : Int) (b : Nat), b ≠ 0 ∧ CRing.mul (CRing.natCast b) x = CRing.intCast a

theorem isInt_zero : IsInt (CRing.zero : K) := ⟨0, rfl⟩
theorem isInt_one : IsInt (CRing.one : K) := ⟨1, by simp [CRing.intCast, CRing.natCast, CRing.zero_add]⟩

theorem isRat_of_isInt {x : K} (h : IsInt x) : IsRat x := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨a, 1, Nat.one_ne_zero, ?_⟩
  simp [CRing.natCast, CRing.zero_add, CRing.one_mul]

theorem isRat_add {x y : K} (hx : IsRat x) (hy : IsRat y) : IsRat (CRing.add x y) := by
  obtain ⟨a, b, hb, h1⟩ := hx
  obtain ⟨c, d, hd, h2⟩ := hy
  refine ⟨a * (d : Int) + c * (b : Int), b * d, Nat.mul_ne_zero hb hd, ?_⟩
  rw [CRing.natCast_mul, CRing.left_distrib]
  have t1 : CRing.mul (CRing.mul (CRing.natCast b) (CRing.natCast d)) x
          = CRing.mul (CRing.intCast a) (CRing.intCast (d : Int)) := by
    rw [CRing.mul_comm (CRing.natCast b) (CRing.natCast d), CRing.mul_assoc, h1, CRing.mul_comm]
    rfl
  have t2 : CRing.mul (CRing.mul (CRing.natCast b) (CRing.natCast d)) y
          = CRing.mul (CRing.intCast c) (CRing.intCast (b : Int)) := by
    rw [CRing.mul_assoc, h2, CRing.mul_comm]
    rfl
  rw [t1, t2, ← CRing.intCast_mul, ← CRing.intCast_mul, ← CRing.intCast_add]

theorem isRat_neg {x : K} (hx : IsRat x) : IsRat (CRing.neg x) := by
  obtain ⟨a, b, hb, h⟩ := hx
  refine ⟨-a, b, hb, ?_⟩
  rw [CRing.mul_neg, h, CRing.intCast_neg]

theorem isRat_sub {x y : K} (hx : IsRat x) (hy : IsRat y) : IsRat (CRing.sub x y) :=
  isRat_add hx (isRat_neg hy)

theorem isRat_mul {x y : K} (hx : IsRat x) (hy : IsRat y) : IsRat (CRing.mul x y) := by
  obtain ⟨a, b, hb, h1⟩ := hx
  obtain ⟨c, d, hd, h2⟩ := hy
  refine ⟨a * c, b * d, Nat.mul_ne_zero hb hd, ?_⟩
  rw [CRing.natCast_mul, CRing.mul_assoc, ← CRing.mul_assoc (CRing.natCast d) x y,
      CRing.mul_comm (CRing.natCast d) x, CRing.mul_assoc x (CRing.natCast d) y, h2,
      ← CRing.mul_assoc, h1, CRing.intCast_mul]

theorem isRat_div_nat {x : K} {k : Nat} (hk : k ≠ 0) (h : IsRat (CRing.mul (CRing.natCast k) x)) :
    IsRat x := by
  obtain ⟨a, b, hb, h1⟩ := h
  refine ⟨a, b * k, Nat.mul_ne_zero hb hk, ?_⟩
  rw [CRing.natCast_mul, CRing.mul_assoc, h1]

theorem isRat_finSum {n : Nat} {f : Fin n → K} (h : ∀ i, IsRat (f i)) : IsRat (CRing.finSum f) := by
  induction n with
  | zero => exact isRat_of_isInt isInt_zero
  | succ m ih =>
    simp only [CRing.finSum]
    exact isRat_add (ih fun i => h i.castSucc) (h (Fin.last m))

/-- Part 1: If `f ∈ K[x]` is monic of degree `d` and `f^k` has rational coefficients (`k ≥ 1`),
    then `f` has rational coefficients. -/
theorem poly_pow_rat_imp_rat (f : Poly K) (d k : Nat) (hk : 0 < k)
    (hdeg : Poly.DegLe f d) (hmonic : f.coeff d = CRing.one)
    (hpow : ∀ n, IsRat ((CRing.pow f k).coeff n)) :
    ∀ j, j ≤ d → IsRat (f.coeff (d - j)) := by
  intro j
  refine Nat.strongRecOn (motive := fun j => j ≤ d → IsRat (f.coeff (d - j))) j ?_
  intro j ih hjd
  cases j with
    | zero =>
      rw [Nat.sub_zero, hmonic]
      exact isRat_of_isInt isInt_one
    | succ j' =>
      have hdecomp : ∀ m : Nat, 0 < m → ∃ R : K, IsRat R ∧
          (CRing.pow f m).coeff (m * d - (j' + 1)) =
            CRing.add (CRing.mul (CRing.natCast m) (f.coeff (d - (j' + 1)))) R := by
        intro m
        induction m with
        | zero => intro h0; omega
        | succ m ihm =>
          intro _
          cases m with
          | zero =>
            refine ⟨CRing.zero, isRat_of_isInt isInt_zero, ?_⟩
            have h1 : CRing.pow f 1 = f := by
              show Poly.mul Poly.one f = f; exact Poly.one_mul f
            rw [h1]
            have h01 : (0 + 1) * d = d := by rw [Nat.zero_add, Nat.one_mul]
            rw [h01]
            simp only [CRing.natCast, CRing.zero_add, CRing.one_mul, CRing.add_zero]
          | succ m' =>
            obtain ⟨Rm, hRm, hmeq⟩ := ihm (Nat.succ_pos m')
            let m := m' + 1
            have hmd_ge : j' + 1 ≤ m * d := by
              have : 1 * d ≤ m * d := Nat.mul_le_mul_right d (Nat.succ_pos m')
              omega
            let N := (m + 1) * d - (j' + 1)
            have hN_eq : (m + 1) * d = m * d + d := Nat.succ_mul m d
            have hi1_lt : m * d < N + 1 := by
              change m * d < (m + 1) * d - (j' + 1) + 1
              omega
            have hi2_lt : m * d - (j' + 1) < N + 1 := by omega
            let idx1 : Fin (N + 1) := ⟨m * d, hi1_lt⟩
            let idx2 : Fin (N + 1) := ⟨m * d - (j' + 1), hi2_lt⟩
            have hne12 : idx1 ≠ idx2 := by
              intro h; have := congrArg Fin.val h; dsimp [idx1, idx2] at this; omega
            let term : Fin (N + 1) → K := fun i =>
              CRing.mul ((CRing.pow f m).coeff i.val) (f.coeff (N - i.val))
            let rest : Fin (N + 1) → K := fun i =>
              if i = idx1 ∨ i = idx2 then CRing.zero else term i
            have hsum_split : CRing.finSum term =
                CRing.add (term idx1) (CRing.add (term idx2) (CRing.finSum rest)) := by
              have hpoint : ∀ i : Fin (N + 1), term i =
                  CRing.add (if i = idx1 then term idx1 else CRing.zero)
                    (CRing.add (if i = idx2 then term idx2 else CRing.zero) (rest i)) := by
                intro i
                by_cases h1 : i = idx1
                · subst h1; simp [rest, hne12, CRing.zero_add, CRing.add_zero]
                · by_cases h2 : i = idx2
                  · subst h2; simp [rest, h1, CRing.zero_add, CRing.add_zero]
                  · simp [rest, h1, h2, CRing.zero_add]
              rw [CRing.finSum_congr hpoint, CRing.finSum_add, CRing.finSum_add,
                  CRing.finSum_single, CRing.finSum_single]
            have ht1 : term idx1 = f.coeff (d - (j' + 1)) := by
              dsimp [term, idx1]
              rw [Poly.coeff_pow_top hdeg m, hmonic]
              have hpow1 : CRing.pow (CRing.one : K) m = CRing.one := by
                induction m with
                | zero => rfl
                | succ t iht => rw [CRing.pow, iht, CRing.one_mul]
              rw [hpow1, CRing.one_mul]
              congr 1; dsimp [N]; omega
            have ht2 : term idx2 = CRing.add (CRing.mul (CRing.natCast m) (f.coeff (d - (j' + 1)))) Rm := by
              dsimp [term, idx2]
              have hsub : N - (m * d - (j' + 1)) = d := by dsimp [N]; omega
              rw [hsub, hmonic, CRing.mul_one, hmeq]
            have hrest_rat : ∀ i : Fin (N + 1), IsRat (rest i) := by
              intro i
              dsimp [rest]
              split
              · exact isRat_of_isInt isInt_zero
              · rename_i hnot
                have hne1 : i.val ≠ m * d := fun h => hnot (Or.inl (Fin.ext h))
                have hne2 : i.val ≠ m * d - (j' + 1) := fun h => hnot (Or.inr (Fin.ext h))
                dsimp [term]
                by_cases hgt1 : m * d < i.val
                · rw [Poly.degLe_pow hdeg m i.val hgt1, CRing.zero_mul]
                  exact isRat_of_isInt isInt_zero
                · by_cases hgt2 : d < N - i.val
                  · rw [hdeg (N - i.val) hgt2, CRing.mul_zero]
                    exact isRat_of_isInt isInt_zero
                  · have hlt_b : d - (N - i.val) < j' + 1 := by dsimp [N] at *; omega
                    have hle_b : d - (N - i.val) ≤ d := Nat.sub_le d _
                    have hf_rat : IsRat (f.coeff (N - i.val)) := by
                      have heq : N - i.val = d - (d - (N - i.val)) := by omega
                      rw [heq]; exact ih _ hlt_b hle_b
                    have hfm_rat : ∀ (r idx : Nat), r * d - idx < j' + 1 → IsRat ((CRing.pow f r).coeff idx) := by
                      intro r
                      induction r with
                      | zero =>
                        intro idx _
                        simp only [CRing.pow, CRing.one, Poly.one]
                        split
                        · exact isRat_of_isInt isInt_one
                        · exact isRat_of_isInt isInt_zero
                      | succ r ihr =>
                        intro idx hidx
                        show IsRat (CRing.finSum (n := idx + 1) (fun t =>
                          CRing.mul ((CRing.pow f r).coeff t.val) (f.coeff (idx - t.val))))
                        apply isRat_finSum; intro t
                        by_cases ht1 : r * d < t.val
                        · rw [Poly.degLe_pow hdeg r t.val ht1, CRing.zero_mul]
                          exact isRat_of_isInt isInt_zero
                        · by_cases ht2 : d < idx - t.val
                          · rw [hdeg (idx - t.val) ht2, CRing.mul_zero]
                            exact isRat_of_isInt isInt_zero
                          · apply isRat_mul
                            · apply ihr t.val
                              rw [Nat.succ_mul] at hidx; omega
                            · have hlt_t : d - (idx - t.val) < j' + 1 := by
                                rw [Nat.succ_mul] at hidx; omega
                              have heq : idx - t.val = d - (d - (idx - t.val)) := by omega
                              rw [heq]; exact ih _ hlt_t (Nat.sub_le d _)
                    apply isRat_mul
                    · exact hfm_rat m i.val (by dsimp [N] at *; omega)
                    · exact hf_rat
            refine ⟨CRing.add Rm (CRing.finSum rest), isRat_add hRm (isRat_finSum hrest_rat), ?_⟩
            show CRing.finSum term = _
            rw [hsum_split, ht1, ht2]
            have hnat_succ : CRing.natCast (R := K) (m' + 1 + 1) = CRing.add (CRing.natCast (m' + 1)) CRing.one := rfl
            rw [hnat_succ, CRing.right_distrib, CRing.one_mul]
            have hadd_rearr : ∀ a b c d : K,
                CRing.add a (CRing.add (CRing.add b c) d) = CRing.add (CRing.add b a) (CRing.add c d) := by
              intro a b c d
              rw [← CRing.add_assoc a (CRing.add b c) d, ← CRing.add_assoc a b c,
                  CRing.add_comm a b, CRing.add_assoc (CRing.add b a) c d]
            exact hadd_rearr _ _ _ _
      obtain ⟨R, hR, heq⟩ := hdecomp k hk
      have hpow_rat := hpow (k * d - (j' + 1))
      rw [heq] at hpow_rat
      have hkmul : IsRat (CRing.mul (CRing.natCast k) (f.coeff (d - (j' + 1)))) := by
        have hsub : CRing.mul (CRing.natCast k) (f.coeff (d - (j' + 1)))
                  = CRing.sub (CRing.add (CRing.mul (CRing.natCast k) (f.coeff (d - (j' + 1)))) R) R := by
          unfold CRing.sub; rw [CRing.add_assoc, CRing.add_right_neg, CRing.add_zero]
        rw [hsub]
        exact isRat_sub hpow_rat hR
      exact isRat_div_nat (Nat.ne_of_gt hk) hkmul

/-- Helper: smallest divisor > 1 of a Nat > 1 is prime (in fact, we only need Euclid's lemma). -/
private def minDiv (n : Nat) : Nat :=
  let rec go (d fuel : Nat) : Nat :=
    match fuel with
    | 0 => n
    | fuel' + 1 => if d ∣ n then d else go (d + 1) fuel'
  go 2 n

private theorem minDiv_dvd {n : Nat} (hn : 1 < n) : minDiv n ∣ n := by
  have hgo : ∀ d fuel, d ≥ 2 → n < d + fuel → minDiv.go n d fuel ∣ n := by
    intro d fuel
    induction fuel generalizing d with
    | zero => intro _ _; exact Nat.dvd_refl n
    | succ fuel ih =>
      intro hd hlt
      unfold minDiv.go
      split
      · assumption
      · exact ih (d + 1) (by omega) (by omega)
  exact hgo 2 n (by omega) (by omega)

private theorem minDiv_gt_one {n : Nat} (hn : 1 < n) : 1 < minDiv n := by
  have hgo : ∀ d fuel, 1 < d → 1 < minDiv.go n d fuel := by
    intro d fuel
    induction fuel generalizing d with
    | zero => intro _; exact hn
    | succ fuel ih =>
      intro hd
      unfold minDiv.go
      split
      · exact hd
      · exact ih (d + 1) (by omega)
  exact hgo 2 n (by omega)

private theorem minDiv_minimal {n : Nat} (hn : 1 < n) :
    ∀ d, 1 < d → d ∣ n → minDiv n ≤ d := by
  have hgo : ∀ cur fuel, 1 < cur → n < cur + fuel →
      (∀ t, 1 < t → t < cur → ¬ (t ∣ n)) →
      ∀ d, 1 < d → d ∣ n → minDiv.go n cur fuel ≤ d := by
    intro cur fuel
    induction fuel generalizing cur with
    | zero =>
      intro hcur hlt hno d hd hdn
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
      exact False.elim (hno d hd (by omega) hdn)
    | succ fuel ih =>
      intro hcur hlt hno d hd hdn
      unfold minDiv.go
      split
      · by_cases hlt2 : d < cur
        · exact False.elim (hno d hd hlt2 hdn)
        · omega
      · rename_i hndvd
        apply ih (cur + 1) (by omega) (by omega)
        · intro t ht1 ht2
          by_cases heq : t = cur
          · subst heq; exact hndvd
          · exact hno t ht1 (by omega)
        · exact hd
        · exact hdn
  exact hgo 2 n (by omega) (by omega) (fun t ht1 ht2 => by omega)

private theorem minDiv_prime_mul {n : Nat} (hn : 1 < n) {a b : Nat}
    (h : minDiv n ∣ a * b) : minDiv n ∣ a ∨ minDiv n ∣ b := by
  let p := minDiv n
  have hp1 : 1 < p := minDiv_gt_one hn
  have hpdvd : p ∣ n := minDiv_dvd hn
  have hmin : ∀ d, 1 < d → d ∣ p → d = p := by
    intro d hd hdp
    have hle1 : d ≤ p := Nat.le_of_dvd (by omega) hdp
    have hle2 : p ≤ d := minDiv_minimal hn d hd (Nat.dvd_trans hdp hpdvd)
    omega
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    -- gcd(p, a) = 1 since p has no proper divisors > 1
    have hgcd : Nat.gcd p a = 1 := by
      have hd1 : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hd2 : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      have hpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by omega)
      by_cases hgt : 1 < Nat.gcd p a
      · have heq := hmin (Nat.gcd p a) hgt hd1
        rw [heq] at hd2
        exact False.elim (ha hd2)
      · omega
    -- p ∣ a*b and gcd(p, a) = 1 => p ∣ b via gcd(p*b, a*b) = gcd(p, a)*b = b
    have hmul_gcd : Nat.gcd (p * b) (a * b) = b := by
      rw [Nat.gcd_mul_right, hgcd, Nat.one_mul]
    rw [← hmul_gcd]
    exact Nat.dvd_gcd (Nat.dvd_mul_right p b) h

private theorem minDiv_prime_int_mul {n : Nat} (hn : 1 < n) {a b : Int}
    (h : (minDiv n : Int) ∣ a * b) : (minDiv n : Int) ∣ a ∨ (minDiv n : Int) ∣ b := by
  have hnat : minDiv n ∣ a.natAbs * b.natAbs := by
    obtain ⟨c, hc⟩ := h
    refine ⟨c.natAbs, ?_⟩
    have := congrArg Int.natAbs hc
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this
  have nat_to_int : ∀ x : Int, minDiv n ∣ x.natAbs → (minDiv n : Int) ∣ x := by
    intro x ⟨q, hq⟩
    cases x with
    | ofNat m =>
      refine ⟨(q : Int), ?_⟩
      change (m : Int) = (minDiv n : Int) * (q : Int)
      have hm : m = minDiv n * q := hq
      rw [hm, Int.natCast_mul]
    | negSucc m =>
      refine ⟨-(q : Int), ?_⟩
      change -((m + 1 : Nat) : Int) = (minDiv n : Int) * (-(q : Int))
      have hm : m + 1 = minDiv n * q := hq
      rw [hm, Int.mul_neg, Int.natCast_mul]
  cases minDiv_prime_mul hn hnat with
  | inl ha => exact Or.inl (nat_to_int a ha)
  | inr hb => exact Or.inr (nat_to_int b hb)

/-- Integer polynomial power coefficient divisibility by prime p. -/
private def intPolyPowSum (f : Nat → Int) (h : Nat → Int) (n : Nat) : Nat → Int
  | 0 => f 0 * h n
  | i + 1 => intPolyPowSum f h n i + f (i + 1) * h (n - (i + 1))

private def intPolyPow (h : Nat → Int) : Nat → Nat → Int
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => intPolyPowSum (intPolyPow h k) h n n

private theorem intPolyPow_cast {K : Type u} [Field0 K] (h : Nat → Int) (k : Nat) :
    ∀ n, CRing.intCast (R := K) (intPolyPow h k n) =
      (CRing.pow (Poly.mk (fun i => CRing.intCast (R := K) (h i))) k).coeff n := by
  induction k with
  | zero =>
    intro n
    simp only [intPolyPow, CRing.pow, CRing.one, Poly.one]
    split
    · simp [CRing.intCast, CRing.natCast, CRing.zero_add]
    · rfl
  | succ k ih =>
    intro n
    show CRing.intCast (R := K) (intPolyPowSum (intPolyPow h k) h n n) =
      CRing.finSum (n := n + 1) (fun i =>
        CRing.mul ((CRing.pow (Poly.mk (fun j => CRing.intCast (R := K) (h j))) k).coeff i.val)
                  (CRing.intCast (R := K) (h (n - i.val))))
    have hsum : ∀ m (hm : m ≤ n),
        CRing.intCast (R := K) (intPolyPowSum (intPolyPow h k) h n m) =
        CRing.finSum (n := m + 1) (fun i =>
          CRing.mul ((CRing.pow (Poly.mk (fun j => CRing.intCast (R := K) (h j))) k).coeff i.val)
                    (CRing.intCast (R := K) (h (n - i.val)))) := by
      intro m
      induction m with
      | zero =>
        intro _
        change CRing.intCast (R := K) (intPolyPow h k 0 * h n) =
          CRing.add CRing.zero (CRing.mul ((CRing.pow (Poly.mk (fun j => CRing.intCast (R := K) (h j))) k).coeff 0)
            (CRing.intCast (R := K) (h (n - 0))))
        rw [CRing.zero_add, Nat.sub_zero, CRing.intCast_mul, ih 0]
      | succ m ihm =>
        intro hm
        change CRing.intCast (R := K) (intPolyPowSum (intPolyPow h k) h n m + intPolyPow h k (m + 1) * h (n - (m + 1))) =
          CRing.add (CRing.finSum (n := m + 1) (fun i =>
            CRing.mul ((CRing.pow (Poly.mk (fun j => CRing.intCast (R := K) (h j))) k).coeff i.val)
                      (CRing.intCast (R := K) (h (n - i.val)))))
            (CRing.mul ((CRing.pow (Poly.mk (fun j => CRing.intCast (R := K) (h j))) k).coeff (m + 1))
                      (CRing.intCast (R := K) (h (n - (m + 1)))))
        rw [CRing.intCast_add, ihm (by omega), CRing.intCast_mul, ih (m + 1)]
    exact hsum n (Nat.le_refl n)

/-- If `p` is prime, `p ∣ h i` for all `i > m`, and `p ∤ h m`, then `p ∤ (h^k)[k*m]`. -/
private theorem prime_not_dvd_intPolyPow {N : Nat} (hN : 1 < N) (h : Nat → Int) (m : Nat)
    (hm_ndvd : ¬ ((minDiv N : Int) ∣ h m))
    (habove : ∀ i, m < i → (minDiv N : Int) ∣ h i) :
    ∀ k, ¬ ((minDiv N : Int) ∣ intPolyPow h k (k * m)) ∧
         (∀ idx, k * m < idx → (minDiv N : Int) ∣ intPolyPow h k idx) := by
  let p : Int := minDiv N
  have hp1 : 1 < minDiv N := minDiv_gt_one hN
  intro k
  induction k with
  | zero =>
    constructor
    · simp only [Nat.zero_mul, intPolyPow, ite_true]
      intro ⟨c, hc⟩
      have := congrArg Int.natAbs hc
      simp only [Int.natAbs_one, Int.natAbs_mul, Int.natAbs_natCast] at this
      have : minDiv N ≤ 1 := by
        cases hc0 : c.natAbs with
        | zero => rw [hc0, Nat.mul_zero] at this; omega
        | succ c' =>
          rw [hc0] at this
          have hge : minDiv N * 1 ≤ minDiv N * (c' + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos c')
          omega
      omega
    · intro idx hidx
      simp only [Nat.zero_mul] at hidx
      have hne : idx ≠ 0 := by omega
      simp [intPolyPow, hne]
  | succ k ih =>
    obtain ⟨ih_ndvd, ih_above⟩ := ih
    have hsum_dvd : ∀ n j,
        (∀ i, i ≤ j → p ∣ intPolyPow h k i * h (n - i)) →
        p ∣ intPolyPowSum (intPolyPow h k) h n j := by
      intro n j
      induction j with
      | zero => intro hf; exact hf 0 (Nat.le_refl 0)
      | succ j ihj =>
        intro hf
        unfold intPolyPowSum
        exact Int.dvd_add (ihj fun i hi => hf i (by omega)) (hf (j + 1) (Nat.le_refl _))
    constructor
    · let target := (k + 1) * m
      have hother : ∀ i, i ≤ target → i ≠ k * m → p ∣ intPolyPow h k i * h (target - i) := by
        intro i hi hne
        by_cases hgt : k * m < i
        · exact Int.dvd_mul_of_dvd_left (ih_above i hgt)
        · have hgt2 : m < target - i := by dsimp [target]; rw [Nat.succ_mul]; omega
          exact Int.dvd_mul_of_dvd_right (habove (target - i) hgt2)
      have hsplit : ∀ j, j ≤ target →
          (j < k * m → p ∣ intPolyPowSum (intPolyPow h k) h target j) ∧
          (k * m ≤ j → p ∣ (intPolyPowSum (intPolyPow h k) h target j - intPolyPow h k (k * m) * h m)) := by
        intro j
        induction j with
        | zero =>
          intro hj
          constructor
          · intro hlt; exact hother 0 (by omega) (by omega)
          · intro hge
            have hkm0 : k * m = 0 := by omega
            have hsub : target - 0 = m := by dsimp [target]; rw [Nat.succ_mul, hkm0]; omega
            change p ∣ (intPolyPow h k 0 * h target - intPolyPow h k (k * m) * h m)
            have ht : target = m := by dsimp [target]; rw [Nat.succ_mul, hkm0]; omega
            rw [hkm0, ht, Int.sub_self]
            exact Int.dvd_zero p
        | succ j ihj =>
          intro hj
          obtain ⟨ih_lt, ih_ge⟩ := ihj (by omega)
          constructor
          · intro hlt
            unfold intPolyPowSum
            exact Int.dvd_add (ih_lt (by omega)) (hother (j + 1) hj (by omega))
          · intro hge
            unfold intPolyPowSum
            by_cases heq : j + 1 = k * m
            · have hsub : target - k * m = m := by dsimp [target]; rw [Nat.succ_mul]; omega
              rw [heq, hsub]
              have hsimp : intPolyPowSum (intPolyPow h k) h target j + intPolyPow h k (k * m) * h m
                         - intPolyPow h k (k * m) * h m = intPolyPowSum (intPolyPow h k) h target j := by omega
              rw [hsimp]
              exact ih_lt (by omega)
            · have hsimp : intPolyPowSum (intPolyPow h k) h target j + intPolyPow h k (j + 1) * h (target - (j + 1))
                         - intPolyPow h k (k * m) * h m
                         = (intPolyPowSum (intPolyPow h k) h target j - intPolyPow h k (k * m) * h m)
                           + intPolyPow h k (j + 1) * h (target - (j + 1)) := by omega
              rw [hsimp]
              exact Int.dvd_add (ih_ge (by omega)) (hother (j + 1) hj heq)
      have hkm_le : k * m ≤ target := by dsimp [target]; rw [Nat.succ_mul]; omega
      have hdiff := (hsplit target (Nat.le_refl target)).2 hkm_le
      intro hdvd
      have hdvd' : p ∣ intPolyPowSum (intPolyPow h k) h target target := hdvd
      have hterm : p ∣ intPolyPow h k (k * m) * h m := by
        have : intPolyPow h k (k * m) * h m =
            intPolyPowSum (intPolyPow h k) h target target -
            (intPolyPowSum (intPolyPow h k) h target target - intPolyPow h k (k * m) * h m) := by omega
        rw [this]
        exact Int.dvd_sub hdvd' hdiff
      cases minDiv_prime_int_mul hN hterm with
      | inl h1 => exact ih_ndvd h1
      | inr h2 => exact hm_ndvd h2
    · intro idx hidx
      show p ∣ intPolyPowSum (intPolyPow h k) h idx idx
      apply hsum_dvd idx idx
      intro i hi
      by_cases hgt : k * m < i
      · exact Int.dvd_mul_of_dvd_left (ih_above i hgt)
      · have hgt2 : m < idx - i := by rw [Nat.succ_mul] at hidx; omega
        exact Int.dvd_mul_of_dvd_right (habove (idx - i) hgt2)

/-- Part 2 (Gauss's Lemma for k-th roots):
    If `f ∈ K[x]` is monic of degree `d` and `f^k` has integer coefficients (`k ≥ 1`),
    then `f` has integer coefficients! -/
theorem poly_pow_int_imp_int (f : Poly K) (d k : Nat) (hk : 0 < k)
    (hdeg : Poly.DegLe f d) (hmonic : f.coeff d = CRing.one)
    (hpow : ∀ n, IsInt ((CRing.pow f k).coeff n)) :
    ∀ n, IsInt (f.coeff n) := by
  -- Step 1: Every coefficient of f is rational
  have hrat : ∀ i, i ≤ d → IsRat (f.coeff i) := by
    intro i hi
    have h1 := poly_pow_rat_imp_rat f d k hk hdeg hmonic (fun n => isRat_of_isInt (hpow n)) (d - i) (Nat.sub_le d i)
    have hsub : d - (d - i) = i := by omega
    rw [hsub] at h1; exact h1
  -- Step 2: Common denominator D > 0 such that D * f[i] = h[i] ∈ ℤ for all i
  have hcommon : ∀ m, m ≤ d + 1 → ∃ (D : Nat), 0 < D ∧
      ∀ i, i < m → ∃ a : Int, CRing.mul (CRing.natCast D) (f.coeff i) = CRing.intCast a := by
    intro m
    induction m with
    | zero => intro _; exact ⟨1, Nat.one_pos, fun i hi => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨D, hD, hDi⟩ := ih (by omega)
      obtain ⟨a, b, hb, hab⟩ := hrat m (by omega)
      refine ⟨D * b, Nat.mul_pos hD (Nat.pos_of_ne_zero hb), ?_⟩
      intro i hi
      by_cases him : i < m
      · obtain ⟨ai, hai⟩ := hDi i him
        refine ⟨ai * (b : Int), ?_⟩
        rw [CRing.natCast_mul, CRing.mul_comm (CRing.natCast D) (CRing.natCast b),
            CRing.mul_assoc, hai, CRing.mul_comm, CRing.intCast_mul]; rfl
      · have heq : i = m := by omega
        subst heq
        refine ⟨(D : Int) * a, ?_⟩
        rw [CRing.natCast_mul, CRing.mul_assoc, hab, CRing.intCast_mul]; rfl
  obtain ⟨D0, hD0, hD0i⟩ := hcommon (d + 1) (Nat.le_refl _)
  -- Extract h0 : Nat → Int with D0 * f[i] = h0[i] (and h0[i] = 0 for i > d)
  have hex_h0 : ∃ h0 : Nat → Int, (∀ i, CRing.mul (CRing.natCast D0) (f.coeff i) = CRing.intCast (h0 i)) ∧
      (∀ i, d < i → h0 i = 0) := by
    let h0 : Nat → Int := fun i =>
      if hi : i < d + 1 then Classical.choose (hD0i i hi) else 0
    refine ⟨h0, ?_, ?_⟩
    · intro i
      dsimp [h0]
      split
      · rename_i hi; exact Classical.choose_spec (hD0i i hi)
      · rename_i hnot
        have hgt : d < i := by omega
        rw [hdeg i hgt, CRing.mul_zero]; rfl
    · intro i hi
      dsimp [h0]
      have hnot : ¬ (i < d + 1) := by omega
      simp [hnot]
  obtain ⟨h0, hh0_eq, hh0_zero⟩ := hex_h0
  -- Step 3: Minimize D > 0 such that ∃ h : Nat → Int with D * f[i] = h[i] and h[i] = 0 for i > d
  -- Using well-foundedness of Nat (find smallest D ≥ 1)
  have hmin : ∃ D : Nat, 0 < D ∧
      (∃ h : Nat → Int, (∀ i, CRing.mul (CRing.natCast D) (f.coeff i) = CRing.intCast (h i)) ∧
                        (∀ i, d < i → h i = 0)) ∧
      (∀ D', 0 < D' → D' < D →
        ¬ ∃ h : Nat → Int, (∀ i, CRing.mul (CRing.natCast D') (f.coeff i) = CRing.intCast (h i)) ∧
                           (∀ i, d < i → h i = 0)) := by
    let P : Nat → Prop := fun D => 0 < D ∧
      ∃ h : Nat → Int, (∀ i, CRing.mul (CRing.natCast D) (f.coeff i) = CRing.intCast (h i)) ∧
                       (∀ i, d < i → h i = 0)
    have hP0 : P D0 := ⟨hD0, h0, hh0_eq, hh0_zero⟩
    -- Strong induction on D0 to find minimal witness
    suffices ∀ M, P M → ∃ D, P D ∧ ∀ D', D' < D → ¬ P D' by
      obtain ⟨D, ⟨hD, hh⟩, hleast⟩ := this D0 hP0
      exact ⟨D, hD, hh, fun D' hD' hlt hex => hleast D' hlt ⟨hD', hex⟩⟩
    intro M
    refine Nat.strongRecOn (motive := fun M => P M → ∃ D, P D ∧ ∀ D', D' < D → ¬ P D') M ?_
    intro M ih hPM
    by_cases hex : ∃ D', D' < M ∧ P D'
    · obtain ⟨D', hlt, hPD'⟩ := hex
      exact ih D' hlt hPD'
    · refine ⟨M, hPM, fun D' hlt hPD' => hex ⟨D', hlt, hPD'⟩⟩
  obtain ⟨D, hD_pos, ⟨h, hh_eq, hh_zero⟩, hD_min⟩ := hmin
  -- Step 4: Show D = 1!
  have hD_eq_one : D = 1 := by
    by_cases hD1 : D = 1
    · exact hD1
    · exfalso
      have hD_gt1 : 1 < D := by omega
      let p := minDiv D
      have hp1 : 1 < p := minDiv_gt_one hD_gt1
      have hpD : p ∣ D := minDiv_dvd hD_gt1
      -- Case 1: p divides ALL h[i] -> contradict minimality of D with D' = D / p!
      by_cases hall : ∀ i, (p : Int) ∣ h i
      · obtain ⟨D', hDD'⟩ := hpD
        have hD'_pos : 0 < D' := by
          cases D' with
          | zero => rw [Nat.mul_zero] at hDD'; omega
          | succ _ => exact Nat.succ_pos _
        have hD'_lt : D' < D := by
          rw [hDD']
          have : 1 * D' < p * D' := Nat.mul_lt_mul_of_pos_right hp1 hD'_pos
          omega
        apply hD_min D' hD'_pos hD'_lt
        let h' : Nat → Int := fun i => h i / (p : Int)
        refine ⟨h', ?_, ?_⟩
        · intro i
          obtain ⟨q, hq⟩ := hall i
          have hp_ne : (p : Int) ≠ 0 := by omega
          have hh'i : h' i = q := by
            dsimp [h']; rw [hq, Int.mul_ediv_cancel_left q hp_ne]
          rw [hh'i]
          apply Field0.mul_left_cancel (a := CRing.natCast p) (Field0.natCast_ne_zero (by omega))
          rw [← CRing.mul_assoc, ← CRing.natCast_mul, ← hDD', hh_eq i, hq, CRing.intCast_mul]
          rfl
        · intro i hi
          dsimp [h']; rw [hh_zero i hi]; simp
      · -- Case 2: Some h[i] is not divisible by p. Pick largest such m ≤ d!
        have hex_ndvd : ∃ m, m ≤ d ∧ ¬ ((p : Int) ∣ h m) ∧ ∀ i, m < i → (p : Int) ∣ h i := by
          have hex_some : ∃ i, ¬ ((p : Int) ∣ h i) := by
            apply Classical.byContradiction
            intro hno
            apply hall; intro i
            apply Classical.byContradiction
            intro hni; exact hno ⟨i, hni⟩
          suffices ∀ M, (∀ i, M < i → (p : Int) ∣ h i) → (∃ i, i ≤ M ∧ ¬ ((p : Int) ∣ h i)) →
              ∃ m, m ≤ M ∧ ¬ ((p : Int) ∣ h m) ∧ ∀ i, m < i → (p : Int) ∣ h i by
            apply this d (fun i hi => by rw [hh_zero i hi]; exact Int.dvd_zero _)
            obtain ⟨i, hi⟩ := hex_some
            have hile : i ≤ d := by
              apply Classical.byContradiction
              intro hgt; have := hh_zero i (by omega); rw [this] at hi; exact hi (Int.dvd_zero _)
            exact ⟨i, hile, hi⟩
          intro M
          induction M with
          | zero =>
            intro hab ⟨i, hi, hni⟩
            have : i = 0 := by omega
            subst this; exact ⟨0, Nat.le_refl 0, hni, hab⟩
          | succ M ihM =>
            intro hab ⟨i, hi, hni⟩
            by_cases hM : (p : Int) ∣ h (M + 1)
            · have hab' : ∀ j, M < j → (p : Int) ∣ h j := by
                intro j hj
                by_cases hj' : j = M + 1
                · subst hj'; exact hM
                · exact hab j (by omega)
              have hi' : i ≤ M := by
                by_cases heq : i = M + 1
                · subst heq; exact False.elim (hni hM)
                · omega
              obtain ⟨m, hm1, hm2, hm3⟩ := ihM hab' ⟨i, hi', hni⟩
              exact ⟨m, by omega, hm2, hm3⟩
            · exact ⟨M + 1, Nat.le_refl _, hM, hab⟩
        obtain ⟨m, _, hm_ndvd, habove⟩ := hex_ndvd
        have hndvd := (prime_not_dvd_intPolyPow hD_gt1 h m hm_ndvd habove k).1
        -- On the other hand, (D * f)^k = D^k * f^k, so intPolyPow h k (k*m) = D^k * c ∈ ℤ!
        obtain ⟨c, hc⟩ := hpow (k * m)
        have hpoly_eq : Poly.mk (fun i => CRing.intCast (R := K) (h i))
                      = Poly.mul (Poly.const (CRing.natCast D)) f := by
          apply Poly.ext; intro i
          simp only [Poly.mul, Poly.const]
          have h1 : (fun j : Fin (i + 1) => CRing.mul (if j.val = 0 then CRing.natCast D else CRing.zero) (f.coeff (i - j.val)))
                  = (fun j : Fin (i + 1) => if j = ⟨0, Nat.zero_lt_succ i⟩ then CRing.mul (CRing.natCast D) (f.coeff i) else CRing.zero) := by
            funext j
            by_cases hj : j.val = 0
            · have : j = ⟨0, Nat.zero_lt_succ i⟩ := Fin.ext hj
              rw [if_pos hj, if_pos this, hj, Nat.sub_zero]
            · have : j ≠ ⟨0, Nat.zero_lt_succ i⟩ := fun h => hj (congrArg Fin.val h)
              rw [if_neg hj, CRing.zero_mul, if_neg this]
          rw [h1, CRing.finSum_single, hh_eq i]
        have hpow_mul : ∀ (A B : Poly K) (r : Nat),
            CRing.pow (Poly.mul A B) r = Poly.mul (CRing.pow A r) (CRing.pow B r) := by
          intro A B r
          induction r with
          | zero => exact (Poly.one_mul Poly.one).symm
          | succ r ihr =>
            show Poly.mul (CRing.pow (Poly.mul A B) r) (Poly.mul A B)
               = Poly.mul (Poly.mul (CRing.pow A r) A) (Poly.mul (CRing.pow B r) B)
            rw [ihr, Poly.mul_assoc, ← Poly.mul_assoc (CRing.pow B r) A B,
                Poly.mul_comm (CRing.pow B r) A, Poly.mul_assoc A (CRing.pow B r) B,
                ← Poly.mul_assoc]
        have hconst_pow : ∀ (x : K) (r : Nat),
            CRing.pow (Poly.const x) r = Poly.const (CRing.pow x r) := by
          intro x r
          induction r with
          | zero => rfl
          | succ r ihr =>
            show Poly.mul (CRing.pow (Poly.const x) r) (Poly.const x) = Poly.const (CRing.mul (CRing.pow x r) x)
            rw [ihr]
            apply Poly.ext; intro n
            simp only [Poly.mul, Poly.const]
            cases n with
            | zero => simp [CRing.finSum, CRing.zero_add]
            | succ n' =>
              simp only [Nat.succ_ne_zero, ite_false]
              rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun i => by
                by_cases hi : i.val = 0
                · have hne : n' + 1 - i.val ≠ 0 := by omega
                  rw [if_pos hi, if_neg hne, CRing.mul_zero]
                · rw [if_neg hi, CRing.zero_mul])]
              exact CRing.finSum_zero
        have hconst_mul_coeff : ∀ (x : K) (q : Poly K) (n : Nat),
            (Poly.mul (Poly.const x) q).coeff n = CRing.mul x (q.coeff n) := by
          intro x q n
          simp only [Poly.mul, Poly.const]
          have h1 : (fun j : Fin (n + 1) => CRing.mul (if j.val = 0 then x else CRing.zero) (q.coeff (n - j.val)))
                  = (fun j : Fin (n + 1) => if j = ⟨0, Nat.zero_lt_succ n⟩ then CRing.mul x (q.coeff n) else CRing.zero) := by
            funext j
            by_cases hj : j.val = 0
            · have : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hj
              rw [if_pos hj, if_pos this, hj, Nat.sub_zero]
            · have : j ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => hj (congrArg Fin.val h)
              rw [if_neg hj, CRing.zero_mul, if_neg this]
          rw [h1, CRing.finSum_single]
        have hnat_pow : ∀ (a r : Nat), CRing.pow (CRing.natCast (R := K) a) r = CRing.natCast (a ^ r) := by
          intro a r
          induction r with
          | zero => simp [CRing.pow, CRing.natCast, CRing.zero_add]
          | succ r ihr => rw [CRing.pow, ihr, Nat.pow_succ, CRing.natCast_mul]
        have hcast_eq : CRing.intCast (R := K) (intPolyPow h k (k * m))
                      = CRing.intCast (((D ^ k : Nat) : Int) * c) := by
          rw [intPolyPow_cast, hpoly_eq, hpow_mul, hconst_pow, hconst_mul_coeff,
              hnat_pow, hc, CRing.intCast_mul]; rfl
        have hint_eq : intPolyPow h k (k * m) = ((D ^ k : Nat) : Int) * c :=
          Field0.intCast_injective hcast_eq
        have hp_dvd_Dk : (p : Int) ∣ ((D ^ k : Nat) : Int) := by
          have h1 : p ∣ D ^ k := by
            cases k with
            | zero => omega
            | succ k' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd hpD _
          exact Int.natCast_dvd_natCast.mpr h1
        exact hndvd (by rw [hint_eq]; exact Int.dvd_mul_of_dvd_left hp_dvd_Dk)
  -- Step 5: Since D = 1, f[i] = h[i] ∈ ℤ for all i!
  intro n
  refine ⟨h n, ?_⟩
  have h1 := hh_eq n
  rw [hD_eq_one] at h1
  simp [CRing.natCast, CRing.zero_add, CRing.one_mul] at h1
  exact h1

end KthRootIntegrality

/-! ## Section 3: Matrices, Determinants, Characteristic Polynomials, and Idempotent Splitting -/

section Matrices

abbrev Mat (R : Type u) (m : Nat) := Fin m → Fin m → R

namespace Mat

variable {R : Type u} [CRing R]

def zero (m : Nat) : Mat R m := fun _ _ => CRing.zero
def id (m : Nat) : Mat R m := fun i j => if i = j then CRing.one else CRing.zero
def add {m : Nat} (A B : Mat R m) : Mat R m := fun i j => CRing.add (A i j) (B i j)
def neg {m : Nat} (A : Mat R m) : Mat R m := fun i j => CRing.neg (A i j)
def scale {m : Nat} (c : R) (A : Mat R m) : Mat R m := fun i j => CRing.mul c (A i j)
def mul {m : Nat} (A B : Mat R m) : Mat R m :=
  fun i j => CRing.finSum (fun k => CRing.mul (A i k) (B k j))
def trace {m : Nat} (A : Mat R m) : R := CRing.finSum (fun i => A i i)

theorem ext {m : Nat} {A B : Mat R m} (h : ∀ i j, A i j = B i j) : A = B := by
  funext i j; exact h i j

theorem mul_assoc {m : Nat} (A B C : Mat R m) : mul (mul A B) C = mul A (mul B C) := by
  apply ext; intro i j
  simp only [mul]
  rw [CRing.finSum_congr (fun k => CRing.finSum_mul_right _ _)]
  rw [CRing.finSum_comm]
  apply CRing.finSum_congr; intro l
  rw [CRing.finSum_mul_left]
  apply CRing.finSum_congr; intro k
  exact CRing.mul_assoc _ _ _

theorem id_mul {m : Nat} (A : Mat R m) : mul (id m) A = A := by
  apply ext; intro i j
  simp only [mul, id]
  have h : (fun k : Fin m => CRing.mul (if i = k then CRing.one else CRing.zero) (A k j))
         = (fun k : Fin m => if k = i then A i j else CRing.zero) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [CRing.one_mul]
    · have hne : i ≠ k := Ne.symm hk
      simp [hk, hne, CRing.zero_mul]
  rw [h, CRing.finSum_single]

theorem mul_id {m : Nat} (A : Mat R m) : mul A (id m) = A := by
  apply ext; intro i j
  simp only [mul, id]
  have h : (fun k : Fin m => CRing.mul (A i k) (if k = j then CRing.one else CRing.zero))
         = (fun k : Fin m => if k = j then A i j else CRing.zero) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [CRing.mul_one]
    · simp [hk, CRing.mul_zero]
  rw [h, CRing.finSum_single]

theorem mul_zero {m : Nat} (A : Mat R m) : mul A (zero m) = zero m := by
  apply ext; intro i j
  simp only [mul, zero]
  rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]
  exact CRing.finSum_zero

theorem zero_mul {m : Nat} (A : Mat R m) : mul (zero m) A = zero m := by
  apply ext; intro i j
  simp only [mul, zero]
  rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]
  exact CRing.finSum_zero

theorem mul_add {m : Nat} (A B C : Mat R m) : mul A (add B C) = add (mul A B) (mul A C) := by
  apply ext; intro i j
  simp only [mul, add]
  rw [← CRing.finSum_add]
  apply CRing.finSum_congr; intro k
  exact CRing.left_distrib _ _ _

theorem add_mul {m : Nat} (A B C : Mat R m) : mul (add A B) C = add (mul A C) (mul B C) := by
  apply ext; intro i j
  simp only [mul, add]
  rw [← CRing.finSum_add]
  apply CRing.finSum_congr; intro k
  exact CRing.right_distrib _ _ _

theorem scale_mul {m : Nat} (c : R) (A B : Mat R m) : mul (scale c A) B = scale c (mul A B) := by
  apply ext; intro i j
  simp only [mul, scale]
  rw [CRing.finSum_mul_left]
  apply CRing.finSum_congr; intro k
  exact CRing.mul_assoc _ _ _

theorem mul_scale {m : Nat} (A : Mat R m) (c : R) (B : Mat R m) : mul A (scale c B) = scale c (mul A B) := by
  apply ext; intro i j
  simp only [mul, scale]
  rw [CRing.finSum_mul_left]
  apply CRing.finSum_congr; intro k
  rw [← CRing.mul_assoc, CRing.mul_comm (A i k) c, CRing.mul_assoc]

theorem trace_mul_comm {m : Nat} (A B : Mat R m) : trace (mul A B) = trace (mul B A) := by
  simp only [trace, mul]
  rw [CRing.finSum_comm]
  apply CRing.finSum_congr; intro k
  apply CRing.finSum_congr; intro i
  exact CRing.mul_comm _ _

/-- Matrix unit `E r s`. -/
def unit (m : Nat) (r s : Fin m) : Mat R m :=
  fun i j => if i = r ∧ j = s then CRing.one else CRing.zero

theorem unit_mul_mat_unit {m : Nat} (i0 r s j0 : Fin m) (A : Mat R m) :
    mul (unit m i0 r) (mul A (unit m s j0)) = scale (A r s) (unit m i0 j0) := by
  apply ext; intro i j
  simp only [mul, unit, scale]
  by_cases hi : i = i0
  · rw [hi]
    have hinner : ∀ k : Fin m,
        CRing.finSum (fun l => CRing.mul (A k l) (if l = s ∧ j = j0 then CRing.one else CRing.zero)) =
        if j = j0 then A k s else CRing.zero := by
      intro k
      by_cases hj : j = j0
      · rw [hj]
        have hf : (fun l : Fin m => CRing.mul (A k l) (if l = s ∧ j0 = j0 then CRing.one else CRing.zero))
                = (fun l : Fin m => if l = s then A k s else CRing.zero) := by
          funext l
          by_cases hl : l = s
          · rw [hl]; simp [CRing.mul_one]
          · simp [hl, CRing.mul_zero]
        rw [hf, CRing.finSum_single]; simp
      · rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun l => by simp [hj, CRing.mul_zero])]
        rw [CRing.finSum_zero]; simp [hj]
    rw [CRing.finSum_congr (fun k => congrArg (CRing.mul _) (hinner k))]
    have houter : (fun k : Fin m => CRing.mul (if i0 = i0 ∧ k = r then CRing.one else CRing.zero)
                      (if j = j0 then A k s else CRing.zero))
                = (fun k : Fin m => if k = r then (if j = j0 then A r s else CRing.zero) else CRing.zero) := by
      funext k
      by_cases hk : k = r
      · rw [hk]; simp [CRing.one_mul]
      · simp [hk, CRing.zero_mul]
    rw [houter, CRing.finSum_single]
    by_cases hj : j = j0
    · rw [hj]; simp [CRing.mul_one]
    · simp [hj, CRing.mul_zero]
  · rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun k => by simp [hi, CRing.zero_mul])]
    rw [CRing.finSum_zero]; simp [hi, CRing.mul_zero]

/-! Finite products over `Fin m` -/

def finProd {m : Nat} (f : Fin m → R) : R :=
  match m with
  | 0 => CRing.one
  | k + 1 => CRing.mul (finProd (fun i : Fin k => f i.castSucc)) (f (Fin.last k))

theorem finProd_congr {m : Nat} {f g : Fin m → R} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  congr 1; funext i; exact h i

theorem finProd_mul {m : Nat} (f g : Fin m → R) :
    finProd (fun i => CRing.mul (f i) (g i)) = CRing.mul (finProd f) (finProd g) := by
  induction m with
  | zero => simp [finProd, CRing.one_mul]
  | succ k ih =>
    simp only [finProd]
    rw [ih]
    rw [CRing.mul_assoc, ← CRing.mul_assoc (finProd (fun i : Fin k => g i.castSucc)),
        CRing.mul_comm (finProd (fun i : Fin k => g i.castSucc)) (f (Fin.last k)),
        CRing.mul_assoc (f (Fin.last k)), ← CRing.mul_assoc]

/-! Determinants via Laplace / Leibniz over `Fin m → Fin m` -/

/-- Swap two indices in `Fin m`. -/
def swapFin {m : Nat} (a b : Fin m) (x : Fin m) : Fin m :=
  if x = a then b else if x = b then a else x

theorem swapFin_self {m : Nat} (a b x : Fin m) : swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases h1 : x = a
  · subst h1; by_cases h2 : b = x <;> simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swapFin_left {m : Nat} (a b : Fin m) : swapFin a b a = b := by
  simp [swapFin]

theorem swapFin_right {m : Nat} (a b : Fin m) : swapFin a b b = a := by
  unfold swapFin; by_cases h : b = a <;> simp [h]

/-- Skip index `r` in `Fin (m + 1)`. -/
def skipIdx {m : Nat} (r : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < r.val then i.castSucc else i.succ

/-- Remove row `r` and column `c` from a matrix of size `m + 1` to get size `m`. -/
def minor {m : Nat} (A : Mat R (m + 1)) (r c : Fin (m + 1)) : Mat R m :=
  fun i j => A (skipIdx r i) (skipIdx c j)

/-- Sign `(-1)^k` in `R`. -/
def signPow (k : Nat) : R :=
  if k % 2 = 0 then CRing.one else CRing.neg CRing.one

theorem signPow_succ (k : Nat) : signPow (R := R) (k + 1) = CRing.neg (signPow k) := by
  unfold signPow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1, CRing.neg_neg]

/-- Determinant by Laplace expansion along row 0. -/
def det : {m : Nat} → Mat R m → R
  | 0, _ => CRing.one
  | m + 1, A =>
    CRing.finSum (fun j : Fin (m + 1) =>
      CRing.mul (signPow j.val) (CRing.mul (A ⟨0, Nat.zero_lt_succ m⟩ j) (det (minor A ⟨0, Nat.zero_lt_succ m⟩ j))))

theorem det_id (m : Nat) : det (id (R := R) m) = CRing.one := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [det]
    have hterm : (fun j : Fin (m + 1) =>
        CRing.mul (signPow (R := R) j.val) (CRing.mul (id (R := R) (m + 1) ⟨0, Nat.zero_lt_succ m⟩ j)
          (det (minor (id (R := R) (m + 1)) ⟨0, Nat.zero_lt_succ m⟩ j))))
      = (fun j : Fin (m + 1) => if j = ⟨0, Nat.zero_lt_succ m⟩ then CRing.one else CRing.zero) := by
      funext j
      by_cases hj : j = ⟨0, Nat.zero_lt_succ m⟩
      · rw [hj]
        have hminor : minor (id (R := R) (m + 1)) ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ = id m := by
          apply ext; intro a b
          simp only [minor, id, skipIdx]
          have ha : ¬ (a.val < 0) := Nat.not_lt_zero _
          have hb : ¬ (b.val < 0) := Nat.not_lt_zero _
          simp only [ha, hb, ite_false]
          by_cases hab : a = b
          · subst hab; simp
          · have : a.succ ≠ b.succ := fun h => hab (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
            simp [hab, this]
        rw [hminor, ih]
        simp [signPow, id, CRing.one_mul]
      · have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ j := Ne.symm hj
        simp only [id, hne, hj, ite_false, CRing.zero_mul, CRing.mul_zero]
    rw [hterm, CRing.finSum_single]

/-- Replace row `r` of matrix `A` with `v`. -/
def updateRow {m : Nat} (A : Mat R m) (r : Fin m) (v : Fin m → R) : Mat R m :=
  fun i j => if i = r then v j else A i j

private theorem minor_updateRow_zero {m : Nat} (A : Mat R (m + 1)) (u : Fin (m + 1) → R) (j : Fin (m + 1)) :
    minor (updateRow A ⟨0, Nat.zero_lt_succ m⟩ u) ⟨0, Nat.zero_lt_succ m⟩ j =
    minor A ⟨0, Nat.zero_lt_succ m⟩ j := by
  apply ext; intro a b
  simp only [minor, updateRow, skipIdx]
  have ha : ¬ (a.val < 0) := Nat.not_lt_zero _
  have hne : a.succ ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => Nat.succ_ne_zero a.val (congrArg Fin.val h)
  simp only [ha, hne, ite_false]

theorem det_updateRow_add {m : Nat} (A : Mat R m) (r : Fin m) (v w : Fin m → R) :
    det (updateRow A r (fun j => CRing.add (v j) (w j))) =
    CRing.add (det (updateRow A r v)) (det (updateRow A r w)) := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    simp only [det]
    rw [← CRing.finSum_add]
    apply CRing.finSum_congr; intro j
    by_cases hr : r = ⟨0, Nat.zero_lt_succ m⟩
    · subst hr
      rw [minor_updateRow_zero, minor_updateRow_zero, minor_updateRow_zero]
      simp only [updateRow, ite_true]
      rw [CRing.right_distrib, CRing.left_distrib]
    · have hrpos : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr (Fin.ext h))
      let r' : Fin m := ⟨r.val - 1, by omega⟩
      have hr_eq : r'.succ = r := Fin.ext (by simp [r']; omega)
      have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ r := Ne.symm hr
      have hminor_upd : ∀ u : Fin (m + 1) → R,
          minor (updateRow A r u) ⟨0, Nat.zero_lt_succ m⟩ j =
          updateRow (minor A ⟨0, Nat.zero_lt_succ m⟩ j) r' (fun b => u (skipIdx j b)) := by
        intro u; apply ext; intro a b
        simp only [minor, updateRow, skipIdx]
        have ha : ¬ (a.val < 0) := Nat.not_lt_zero _
        simp only [ha, ite_false]
        by_cases har : a = r'
        · subst har; simp [hr_eq]
        · have hne : a.succ ≠ r := fun h => har (by rw [← hr_eq] at h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp [har, hne]
      rw [hminor_upd, hminor_upd, hminor_upd]
      rw [ih (minor A ⟨0, Nat.zero_lt_succ m⟩ j) r' (fun b => v (skipIdx j b)) (fun b => w (skipIdx j b))]
      simp only [updateRow, h0ne, ite_false]
      rw [CRing.left_distrib, CRing.left_distrib]

theorem det_updateRow_scale {m : Nat} (A : Mat R m) (r : Fin m) (c : R) (v : Fin m → R) :
    det (updateRow A r (fun j => CRing.mul c (v j))) = CRing.mul c (det (updateRow A r v)) := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    simp only [det]
    rw [CRing.finSum_mul_left]
    apply CRing.finSum_congr; intro j
    by_cases hr : r = ⟨0, Nat.zero_lt_succ m⟩
    · subst hr
      rw [minor_updateRow_zero, minor_updateRow_zero]
      simp only [updateRow, ite_true]
      rw [CRing.mul_assoc c, ← CRing.mul_assoc (signPow j.val) c,
          CRing.mul_comm (signPow j.val) c, CRing.mul_assoc c]
    · have hrpos : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr (Fin.ext h))
      let r' : Fin m := ⟨r.val - 1, by omega⟩
      have hr_eq : r'.succ = r := Fin.ext (by simp [r']; omega)
      have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ r := Ne.symm hr
      have hminor_upd : ∀ u : Fin (m + 1) → R,
          minor (updateRow A r u) ⟨0, Nat.zero_lt_succ m⟩ j =
          updateRow (minor A ⟨0, Nat.zero_lt_succ m⟩ j) r' (fun b => u (skipIdx j b)) := by
        intro u; apply ext; intro a b
        simp only [minor, updateRow, skipIdx]
        have ha : ¬ (a.val < 0) := Nat.not_lt_zero _
        simp only [ha, ite_false]
        by_cases har : a = r'
        · subst har; simp [hr_eq]
        · have hne : a.succ ≠ r := fun h => har (by rw [← hr_eq] at h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp [har, hne]
      rw [hminor_upd, hminor_upd, ih (minor A ⟨0, Nat.zero_lt_succ m⟩ j) r' (fun b => v (skipIdx j b))]
      simp only [updateRow, h0ne, ite_false]
      rw [← CRing.mul_assoc (A ⟨0, Nat.zero_lt_succ m⟩ j) c, CRing.mul_comm (A ⟨0, Nat.zero_lt_succ m⟩ j) c,
          CRing.mul_assoc c, ← CRing.mul_assoc (signPow j.val) c, CRing.mul_comm (signPow j.val) c,
          CRing.mul_assoc c]

theorem det_updateRow_zero {m : Nat} (A : Mat R m) (r : Fin m) :
    det (updateRow A r (fun _ => CRing.zero)) = CRing.zero := by
  have h : (fun _ : Fin m => (CRing.zero : R)) = (fun j => CRing.mul CRing.zero (A r j)) := by
    funext j; exact (CRing.zero_mul _).symm
  rw [h, det_updateRow_scale, CRing.zero_mul]

/-- Helper: double-skip symmetry for `skipIdx` when `j1 < j2`. -/
theorem skipIdx_comm {m : Nat} (j1 : Fin (m + 2)) (j2 : Fin (m + 1)) (k : Fin m) :
    skipIdx j1 (skipIdx j2 k) =
    if h : j2.val < j1.val then
      skipIdx j2.castSucc (skipIdx ⟨j1.val - 1, by omega⟩ k)
    else
      skipIdx j2.succ (skipIdx ⟨j1.val, by omega⟩ k) := by
  unfold skipIdx
  by_cases h12 : j2.val < j1.val
  · simp only [h12, dite_true]
    by_cases hk1 : k.val < j2.val
    · have hk2 : k.val < j1.val := by omega
      have hk3 : k.val < j1.val - 1 := by omega
      simp only [hk1, hk2, hk3, ite_true, Fin.val_castSucc]
    · by_cases hk3 : k.val < j1.val - 1
      · have hks : k.succ.val < j1.val := by change k.val + 1 < j1.val; omega
        simp only [hk1, hk3, hks, ite_false, ite_true, Fin.val_castSucc]
        apply Fin.ext; simp
      · have hks : ¬ (k.succ.val < j1.val) := by change ¬ (k.val + 1 < j1.val); omega
        have hks2 : ¬ (k.succ.val < j2.val) := by change ¬ (k.val + 1 < j2.val); omega
        simp only [hk1, hk3, hks, hks2, ite_false, Fin.val_castSucc]
  · simp only [h12, dite_false]
    by_cases hk1 : k.val < j1.val
    · have hk2 : k.val < j2.val := by omega
      have hks : k.val < j2.succ.val := by simp; omega
      simp only [hk1, hk2, hks, ite_true, Fin.val_castSucc]
    · by_cases hk2 : k.val < j2.val
      · have hks : k.succ.val < j2.succ.val := Nat.succ_lt_succ hk2
        simp only [hk1, hk2, hks, ite_false, ite_true, Fin.val_castSucc]
        apply Fin.ext; simp
      · have hks1 : ¬ (k.succ.val < j1.val) := by simp; omega
        have hks2 : ¬ (k.succ.val < j2.succ.val) := by simp; omega
        simp only [hk1, hk2, hks1, hks2, ite_false, Fin.val_castSucc]

/-- Skew-symmetry sum cancellation: if `f i j = - f j i` and `f i i = 0`, then `∑_i ∑_j f i j = 0`!
    Wait: over a general CRing (possibly char 2!), we use `f i j + f j i = 0` and `f i i = 0`
    by splitting into `i < j` and `i > j`! -/
theorem finSum_skew_zero {m : Nat} (f : Fin m → Fin m → R)
    (hdiag : ∀ i, f i i = CRing.zero)
    (hskew : ∀ i j, CRing.add (f i j) (f j i) = CRing.zero) :
    CRing.finSum (fun i => CRing.finSum (fun j => f i j)) = CRing.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [CRing.finSum]
    rw [CRing.finSum_add, ih (fun i j => f i.castSucc j.castSucc) (fun i => hdiag _) (fun i j => hskew _ _)]
    rw [CRing.zero_add, hdiag (Fin.last m), CRing.add_zero]
    rw [← CRing.finSum_add]
    rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun i => hskew i.castSucc (Fin.last m))]
    exact CRing.finSum_zero

/-- Determinant vanishes when rows 0 and 1 are equal. -/
theorem det_row0_eq_row1_zero {m : Nat} (A : Mat R (m + 2))
    (h01 : ∀ j, A ⟨0, Nat.zero_lt_succ _⟩ j = A ⟨1, by omega⟩ j) :
    det A = CRing.zero := by
  simp only [det]
  -- Expand minor A 0 j1 along its row 0 (which is row 1 of A!)
  -- Rewrite ∑_{j1 : Fin (m+2)} ∑_{j2 : Fin (m+1)} ... as a double sum over Fin (m+2) × Fin (m+2)
  -- where the (j1, j2) term is 0 if j1 = j2, and otherwise ± A[0,j1]*A[1,j2]*det(minor2)!
  let term : Fin (m + 2) → Fin (m + 2) → R := fun j1 j2 =>
    if hlt : j1.val < j2.val then
      CRing.mul (signPow (j1.val + (j2.val - 1)))
        (CRing.mul (CRing.mul (A ⟨0, by omega⟩ j1) (A ⟨1, by omega⟩ j2))
          (det (minor (minor A ⟨0, by omega⟩ j1) ⟨0, by omega⟩ ⟨j2.val - 1, by omega⟩)))
    else if hgt : j2.val < j1.val then
      CRing.mul (signPow (j1.val + j2.val))
        (CRing.mul (CRing.mul (A ⟨0, by omega⟩ j1) (A ⟨1, by omega⟩ j2))
          (det (minor (minor A ⟨0, by omega⟩ j1) ⟨0, by omega⟩ ⟨j2.val, by omega⟩)))
    else CRing.zero
  have hinner_eq : ∀ j1 : Fin (m + 2),
      CRing.mul (signPow j1.val) (CRing.mul (A ⟨0, by omega⟩ j1)
        (CRing.finSum (fun k : Fin (m + 1) =>
          CRing.mul (signPow k.val) (CRing.mul (minor A ⟨0, by omega⟩ j1 ⟨0, by omega⟩ k)
            (det (minor (minor A ⟨0, by omega⟩ j1) ⟨0, by omega⟩ k))))))
      = CRing.finSum (fun j2 : Fin (m + 2) => term j1 j2) := by
    intro j1
    rw [CRing.finSum_mul_left, CRing.finSum_mul_left]
    -- Match Fin (m + 1) with Fin (m + 2) \ {j1} via skipIdx j1!
    have hskip_sum : ∀ (g : Fin (m + 2) → R), g j1 = CRing.zero →
        CRing.finSum (fun k : Fin (m + 1) => g (skipIdx j1 k)) = CRing.finSum g := by
      intro g hg
      -- Prove for any m1, r : Fin (m1 + 1), g r = 0 => ∑_{k : Fin m1} g (skipIdx r k) = ∑_{j : Fin (m1 + 1)} g j
      suffices ∀ (n : Nat) (r : Fin (n + 1)) (h : Fin (n + 1) → R), h r = CRing.zero →
          CRing.finSum (fun k : Fin n => h (skipIdx r k)) = CRing.finSum h from
        this (m + 1) j1 g hg
      intro n
      induction n with
      | zero =>
        intro r h hr
        have hr0 : r = Fin.last 0 := Fin.ext (by omega)
        subst hr0
        change CRing.zero = CRing.add CRing.zero (h (Fin.last 0))
        rw [hr, CRing.add_zero]
      | succ n ihn =>
        intro r h hr
        by_cases hrl : r = Fin.last (n + 1)
        · subst hrl
          change CRing.finSum (fun k : Fin (n + 1) => h (skipIdx (Fin.last (n + 1)) k))
               = CRing.add (CRing.finSum (fun i : Fin (n + 1) => h i.castSucc)) (h (Fin.last (n + 1)))
          rw [hr, CRing.add_zero]
          apply CRing.finSum_congr; intro k
          unfold skipIdx; simp [k.isLt]
        · have hrlt : r.val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) (fun h => hrl (Fin.ext h))
          let r' : Fin (n + 1) := ⟨r.val, hrlt⟩
          have hr'_eq : r'.castSucc = r := Fin.ext rfl
          simp only [CRing.finSum]
          have hlast_skip : skipIdx r (Fin.last n) = Fin.last (n + 1) := by
            unfold skipIdx; have : ¬ (n < r.val) := by omega
            simp only [Fin.val_last, this, ite_false]; exact Fin.ext rfl
          rw [hlast_skip]
          congr 1
          have hcast_skip : ∀ k : Fin n, skipIdx r k.castSucc = (skipIdx r' k).castSucc := by
            intro k; unfold skipIdx
            by_cases hk : k.val < r.val
            · simp [hk, r']
            · simp only [Fin.val_castSucc, hk, ite_false, r']; exact Fin.ext rfl
          rw [CRing.finSum_congr (fun k => congrArg h (hcast_skip k))]
          exact ihn r' (fun i => h i.castSucc) (by rw [hr'_eq]; exact hr)
    rw [← hskip_sum (term j1) (by dsimp [term]; simp)]
    apply CRing.finSum_congr; intro k
    have hrow1 : minor A ⟨0, by omega⟩ j1 ⟨0, by omega⟩ k = A ⟨1, by omega⟩ (skipIdx j1 k) := by
      simp only [minor, skipIdx]
      have h0 : ¬ ((0 : Nat) < 0) := Nat.lt_irrefl 0
      simp only [h0, ite_false]; rfl
    rw [hrow1]
    dsimp [term]
    have hsign_mul : ∀ a b : Nat, CRing.mul (signPow (R := R) a) (signPow b) = signPow (a + b) := by
      intro a b; unfold signPow
      by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
      · have hab : (a + b) % 2 = 0 := by omega
        simp [ha, hb, hab, CRing.one_mul]
      · have hab : ¬ ((a + b) % 2 = 0) := by omega
        simp [ha, hb, hab, CRing.one_mul]
      · have hab : ¬ ((a + b) % 2 = 0) := by omega
        simp [ha, hb, hab, CRing.mul_one]
      · have hab : (a + b) % 2 = 0 := by omega
        simp [ha, hb, hab, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
    have hrearr : ∀ s1 s2 a1 a2 d : R,
        CRing.mul s1 (CRing.mul a1 (CRing.mul s2 (CRing.mul a2 d))) =
        CRing.mul (CRing.mul s1 s2) (CRing.mul (CRing.mul a1 a2) d) := by
      intro s1 s2 a1 a2 d
      rw [← CRing.mul_assoc a1 s2, CRing.mul_comm a1 s2, CRing.mul_assoc s2 a1,
          ← CRing.mul_assoc s1 s2, ← CRing.mul_assoc a1 a2 d]
    by_cases hk : k.val < j1.val
    · have hsk : skipIdx j1 k = k.castSucc := by unfold skipIdx; simp [hk]
      have hnotlt : ¬ (j1.val < (skipIdx j1 k).val) := by rw [hsk]; simp; omega
      have hgt : (skipIdx j1 k).val < j1.val := by rw [hsk]; simp; omega
      simp only [hnotlt, hgt, dite_false, dite_true]
      have hkv : (skipIdx j1 k).val = k.val := by rw [hsk]; rfl
      have hk_fin : (⟨(skipIdx j1 k).val, by omega⟩ : Fin (m + 1)) = k := Fin.ext hkv
      rw [hk_fin, hkv, ← hsign_mul]
      exact hrearr _ _ _ _ _
    · have hsk : skipIdx j1 k = k.succ := by unfold skipIdx; simp [hk]
      have hlt : j1.val < (skipIdx j1 k).val := by rw [hsk]; simp; omega
      simp only [hlt, dite_true]
      have hval_eq : (skipIdx j1 k).val - 1 = k.val := by rw [hsk]; simp
      have hk_fin : (⟨(skipIdx j1 k).val - 1, by omega⟩ : Fin (m + 1)) = k := Fin.ext hval_eq
      rw [hk_fin, hval_eq, ← hsign_mul]
      exact hrearr _ _ _ _ _
  rw [CRing.finSum_congr hinner_eq]
  apply finSum_skew_zero term
  · intro i; dsimp [term]; simp
  · intro j1 j2
    dsimp [term]
    by_cases hlt : j1.val < j2.val
    · have hnotlt : ¬ (j2.val < j1.val) := by omega
      simp only [hlt, hnotlt, dite_true, dite_false]
      have hmin_eq : minor (minor A 0 j1) 0 ⟨j2.val - 1, by omega⟩ =
                     minor (minor A 0 j2) 0 ⟨j1.val, by omega⟩ := by
        apply ext; intro a b
        simp only [minor]
        congr 1
        have hc := skipIdx_comm j1 ⟨j2.val - 1, by omega⟩ b
        have hnot2 : ¬ (j2.val - 1 < j1.val) := by omega
        simp only [hnot2, dite_false] at hc
        rw [hc]
        have h1 : (⟨j2.val - 1, by omega⟩ : Fin (m + 1)).succ = j2 := Fin.ext (by simp; omega)
        rw [h1]
      have hdet_eq : det (minor (minor A 0 j1) 0 ⟨j2.val - 1, by omega⟩) =
                     det (minor (minor A 0 j2) 0 ⟨j1.val, by omega⟩) :=
        congrArg det hmin_eq
      have hprod_eq : CRing.mul (A 0 j1) (A 1 j2) =
                      CRing.mul (A 0 j2) (A 1 j1) := by
        have h01' : ∀ j, A 0 j = A 1 j := h01
        rw [h01' j1, h01' j2, CRing.mul_comm]
      rw [hdet_eq, hprod_eq]
      have hsign_opp : signPow (R := R) (j2.val + j1.val) = CRing.neg (signPow (j1.val + (j2.val - 1))) := by
        have : j2.val + j1.val = (j1.val + (j2.val - 1)) + 1 := by omega
        rw [this, signPow_succ]
      rw [hsign_opp, CRing.neg_mul, CRing.add_right_neg]
    · by_cases hgt : j2.val < j1.val
      · simp only [hlt, hgt, dite_false, dite_true]
        have hmin_eq : minor (minor A 0 j1) 0 ⟨j2.val, by omega⟩ =
                       minor (minor A 0 j2) 0 ⟨j1.val - 1, by omega⟩ := by
          apply ext; intro a b
          simp only [minor]
          congr 1
          have hc := skipIdx_comm j1 ⟨j2.val, by omega⟩ b
          simp only [hgt, dite_true] at hc
          rw [hc]
          have h1 : (⟨j2.val, by omega⟩ : Fin (m + 1)).castSucc = j2 := Fin.ext (by simp)
          rw [h1]
        have hdet_eq : det (minor (minor A 0 j1) 0 ⟨j2.val, by omega⟩) =
                       det (minor (minor A 0 j2) 0 ⟨j1.val - 1, by omega⟩) :=
          congrArg det hmin_eq
        have hprod_eq : CRing.mul (A 0 j1) (A 1 j2) =
                        CRing.mul (A 0 j2) (A 1 j1) := by
          have h01' : ∀ j, A 0 j = A 1 j := h01
          rw [h01' j1, h01' j2, CRing.mul_comm]
        rw [hdet_eq, hprod_eq]
        have hsign_opp : signPow (R := R) (j1.val + j2.val) = CRing.neg (signPow (j2.val + (j1.val - 1))) := by
          have : j1.val + j2.val = (j2.val + (j1.val - 1)) + 1 := by omega
          rw [this, signPow_succ]
        rw [hsign_opp, CRing.neg_mul, CRing.add_left_neg]
      · simp only [hlt, hgt, dite_false, CRing.add_zero]

/-- Determinant vanishes when any two adjacent rows `r` and `r + 1` are equal. -/
theorem det_adj_eq_zero {m : Nat} (A : Mat R m) (r : Nat) (hr : r + 1 < m)
    (heq : ∀ j, A ⟨r, by omega⟩ j = A ⟨r + 1, hr⟩ j) :
    det A = CRing.zero := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases r with
      | zero => exact det_row0_eq_row1_zero A heq
      | succ r' =>
        rw [det]
        rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun j => by
          have hmin : det (minor A ⟨0, Nat.zero_lt_succ (m' + 1)⟩ j) = CRing.zero := by
            apply ih (minor A ⟨0, Nat.zero_lt_succ (m' + 1)⟩ j) r' (by omega)
            intro b
            simp only [minor, skipIdx]
            have h1 : ¬ (r' < 0) := Nat.not_lt_zero _
            have h2 : ¬ (r' + 1 < 0) := Nat.not_lt_zero _
            simp only [h1, h2, ite_false]
            exact heq (skipIdx j b)
          rw [hmin, CRing.mul_zero, CRing.mul_zero])]
        exact CRing.finSum_zero

/-- Swapping adjacent rows `r` and `r + 1` negates the determinant. -/
theorem det_swap_adj {m : Nat} (A : Mat R m) (r : Nat) (hr : r + 1 < m) :
    det (fun i => A (swapFin ⟨r, by omega⟩ ⟨r + 1, hr⟩ i)) = CRing.neg (det A) := by
  let i1 : Fin m := ⟨r, by omega⟩
  let i2 : Fin m := ⟨r + 1, hr⟩
  have hne : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  let v1 := A i1
  let v2 := A i2
  let B := updateRow (updateRow A i1 (fun j => CRing.add (v1 j) (v2 j))) i2 (fun j => CRing.add (v1 j) (v2 j))
  have hB0 : det B = CRing.zero := by
    apply det_adj_eq_zero B r hr
    intro j; simp [B, updateRow, i1, i2, hne]
  -- Expand det B by linearity in i2 then in i1:
  -- det B = det(v1,v1) + det(v1,v2) + det(v2,v1) + det(v2,v2) = 0 + det A + det(swapped) + 0
  have hexp : det B = CRing.add (det A) (det (fun i => A (swapFin i1 i2 i))) := by
    dsimp [B]
    rw [det_updateRow_add]
    have hcomm_upd : ∀ (u w : Fin m → R),
        updateRow (updateRow A i1 u) i2 w = updateRow (updateRow A i2 w) i1 u := by
      intro u w; apply ext; intro i j
      simp only [updateRow]
      by_cases h2 : i = i2
      · subst h2; simp [Ne.symm hne]
      · simp [h2]
    rw [hcomm_upd _ v1, det_updateRow_add, hcomm_upd _ v2, det_updateRow_add]
    have hz1 : det (updateRow (updateRow A i2 v1) i1 v1) = CRing.zero := by
      apply det_adj_eq_zero _ r hr
      intro j; simp [updateRow, i1, i2, hne]
    have hz2 : det (updateRow (updateRow A i2 v2) i1 v2) = CRing.zero := by
      apply det_adj_eq_zero _ r hr
      intro j; simp [updateRow, i1, i2, hne]
    have ha1 : updateRow (updateRow A i2 v2) i1 v1 = A := by
      apply ext; intro i j; simp only [updateRow]
      by_cases h1 : i = i1
      · subst h1; simp [v1]
      · by_cases h2 : i = i2
        · subst h2; simp [h1, v2]
        · simp [h1, h2]
    have ha2 : updateRow (updateRow A i2 v1) i1 v2 = fun i => A (swapFin i1 i2 i) := by
      apply ext; intro i j; simp only [updateRow, swapFin]
      by_cases h1 : i = i1
      · subst h1; simp [v2]
      · by_cases h2 : i = i2
        · subst h2; simp [h1, v1]
        · simp [h1, h2]
    rw [hz1, hz2, ha1, ha2, CRing.zero_add, CRing.add_zero, CRing.add_comm]
  rw [hexp] at hB0
  exact (CRing.neg_eq_of_add_eq_zero hB0).symm

/-- Swapping ANY two distinct rows negates the determinant. -/
theorem det_swap_rows {m : Nat} (A : Mat R m) (a b : Fin m) (hab : a ≠ b) :
    det (fun i => A (swapFin a b i)) = CRing.neg (det A) := by
  -- Prove for a.val < b.val by induction on b.val - a.val, then by symmetry
  suffices hlt : ∀ (d : Nat) (A : Mat R m) (a b : Fin m), b.val = a.val + d + 1 →
      det (fun i => A (swapFin a b i)) = CRing.neg (det A) by
    by_cases h : a.val < b.val
    · exact hlt (b.val - a.val - 1) A a b (by omega)
    · have h2 : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun heq => hab (Fin.ext heq.symm))
      have hsw : swapFin a b = swapFin b a := by
        funext x; unfold swapFin
        by_cases h1 : x = a
        · subst h1; simp [hab]
        · by_cases h2 : x = b
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [hsw]
      exact hlt (a.val - b.val - 1) A b a (by omega)
  intro d
  induction d with
  | zero =>
    intro A a b h
    have h1 : a.val + 1 < m := by omega
    have hsw : swapFin a b = swapFin ⟨a.val, by omega⟩ ⟨a.val + 1, h1⟩ := by
      have ha : a = ⟨a.val, by omega⟩ := Fin.ext rfl
      have hb : b = ⟨a.val + 1, h1⟩ := Fin.ext (by omega)
      rw [← ha, ← hb]
    rw [hsw]
    exact det_swap_adj A a.val h1
  | succ d ih =>
    intro A a b h
    let c : Fin m := ⟨a.val + d + 1, by omega⟩
    have hbc : b = ⟨c.val + 1, by dsimp [c]; omega⟩ := Fin.ext (by dsimp [c]; omega)
    have hcomp : ∀ x : Fin m, swapFin a b x = swapFin c b (swapFin a c (swapFin c b x)) := by
      intro x
      have hac : a ≠ c := fun h0 => by have := congrArg Fin.val h0; dsimp [c] at this; omega
      have hcb : c ≠ b := fun h0 => by have := congrArg Fin.val h0; dsimp [c] at this; omega
      have hab' : a ≠ b := fun h0 => by have := congrArg Fin.val h0; omega
      unfold swapFin
      by_cases h1 : x = a
      · subst h1; simp only [ite_true, hac, hab', ite_false, Ne.symm hac, Ne.symm hab', hcb, Ne.symm hcb]
      · by_cases h2 : x = b
        · subst h2; simp only [h1, ite_true, ite_false, Ne.symm hcb, Ne.symm hac, hac, hab']
        · by_cases h3 : x = c
          · subst h3; simp only [h1, h2, ite_true, ite_false, Ne.symm hab', Ne.symm hcb]
          · simp only [h1, h2, h3, ite_false]
    have hmat : (fun i => A (swapFin a b i)) =
                (fun i => (fun j => (fun k => A (swapFin c b k)) (swapFin a c j)) (swapFin c b i)) := by
      funext i; rw [hcomp i]
    rw [hmat]
    have hcb_eq : swapFin c b = swapFin ⟨c.val, by omega⟩ ⟨c.val + 1, by dsimp [c]; omega⟩ := by
      have hc1 : c = ⟨c.val, by omega⟩ := Fin.ext rfl
      rw [← hc1, ← hbc]
    rw [hcb_eq]
    have h1 := det_swap_adj (fun j => (fun k => A (swapFin ⟨c.val, by omega⟩ ⟨c.val + 1, by dsimp [c]; omega⟩ k)) (swapFin a c j)) c.val (by dsimp [c]; omega)
    have h2 := ih (fun k => A (swapFin ⟨c.val, by omega⟩ ⟨c.val + 1, by dsimp [c]; omega⟩ k)) a c (by dsimp [c])
    have h3 := det_swap_adj A c.val (by dsimp [c]; omega)
    rw [h1, h2, h3, CRing.neg_neg]

/-- Determinant vanishes when ANY two distinct rows are equal. -/
theorem det_eq_rows_zero {m : Nat} (A : Mat R m) (a b : Fin m) (hab : a ≠ b)
    (heq : ∀ j, A a j = A b j) : det A = CRing.zero := by
  by_cases hlt : a.val < b.val
  · by_cases hadj : b.val = a.val + 1
    · have ha : a = ⟨a.val, by omega⟩ := Fin.ext rfl
      have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext hadj
      apply det_adj_eq_zero A a.val (by omega)
      intro j; rw [← ha, ← hb]; exact heq j
    · let c : Fin m := ⟨a.val + 1, by omega⟩
      have hcb : c ≠ b := fun h => hadj (congrArg Fin.val h).symm
      have hsw := det_swap_rows A c b hcb
      have hzero : det (fun i => A (swapFin c b i)) = CRing.zero := by
        apply det_adj_eq_zero _ a.val (by omega)
        intro j
        have hac : (⟨a.val, by omega⟩ : Fin m) ≠ c := fun h => by have := congrArg Fin.val h; dsimp [c] at this; omega
        have hab' : (⟨a.val, by omega⟩ : Fin m) ≠ b := fun h => hab (Fin.ext (congrArg Fin.val h))
        have h1 : swapFin c b ⟨a.val, by omega⟩ = a := by
          unfold swapFin; simp only [hac, hab', ite_false]
        have h2 : swapFin c b ⟨a.val + 1, by omega⟩ = b := swapFin_left c b
        rw [h1, h2]; exact heq j
      rw [hzero] at hsw
      have := congrArg CRing.neg hsw
      rw [CRing.neg_neg, CRing.neg_zero] at this
      exact this.symm
  · have h2 : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hab (Fin.ext h.symm))
    by_cases hadj : a.val = b.val + 1
    · have hb : b = ⟨b.val, by omega⟩ := Fin.ext rfl
      have ha : a = ⟨b.val + 1, by omega⟩ := Fin.ext hadj
      apply det_adj_eq_zero A b.val (by omega)
      intro j; rw [← hb, ← ha]; exact (heq j).symm
    · let c : Fin m := ⟨b.val + 1, by omega⟩
      have hca : c ≠ a := fun h => hadj (congrArg Fin.val h).symm
      have hsw := det_swap_rows A c a hca
      have hzero : det (fun i => A (swapFin c a i)) = CRing.zero := by
        apply det_adj_eq_zero _ b.val (by omega)
        intro j
        have hbc : (⟨b.val, by omega⟩ : Fin m) ≠ c := fun h => by have := congrArg Fin.val h; dsimp [c] at this; omega
        have hba : (⟨b.val, by omega⟩ : Fin m) ≠ a := fun h => hab (Fin.ext (congrArg Fin.val h)).symm
        have h1 : swapFin c a ⟨b.val, by omega⟩ = b := by
          unfold swapFin; simp only [hbc, hba, ite_false]
        have h2 : swapFin c a ⟨b.val + 1, by omega⟩ = a := swapFin_left c a
        rw [h1, h2]; exact (heq j).symm
      rw [hzero] at hsw
      have := congrArg CRing.neg hsw
      rw [CRing.neg_neg, CRing.neg_zero] at this
      exact this.symm

/-- Determinant of a row-scaled sum: expanding row `r` of `A` as `∑_k c k * B k`. -/
theorem det_updateRow_finSum {m n : Nat} (A : Mat R m) (r : Fin m) (f : Fin n → Fin m → R) :
    det (updateRow A r (fun j => CRing.finSum (fun k => f k j))) =
    CRing.finSum (fun k => det (updateRow A r (f k))) := by
  induction n with
  | zero =>
    simp only [CRing.finSum]
    exact det_updateRow_zero A r
  | succ n ih =>
    simp only [CRing.finSum]
    rw [det_updateRow_add, ih (fun k => f k.castSucc)]

/-- Key theorem for `det_mul`: `det (fun i j => ∑_k A i k * B k j) = det A * det B`!
    We prove it by expanding the rows of `A * B` one by one and using that any
    alternating multilinear function `F` of `m` rows satisfies `F (A * B) = det A * F B`! -/
theorem det_mul {m : Nat} (A B : Mat R m) : det (mul A B) = CRing.mul (det A) (det B) := by
  -- Prove for ANY alternating multilinear functional F : Mat R m → R that
  -- F (fun i => ∑_k A i k * B k) = det A * F B!
  -- Actually, even simpler: prove by induction on m!
  -- Wait: for a fixed B, let F(A) = det (mul A B).
  -- 1) F is multilinear in the rows of A (from det_updateRow_add and det_updateRow_scale)!
  -- 2) F is alternating in the rows of A (if row a = row b of A, then row a = row b of A*B, so F(A)=0)!
  -- 3) Any alternating multilinear function F : Mat R m → R satisfies F(A) = det A * F(id m)!
  suffices huniq : ∀ (F : Mat R m → R),
      (∀ (M : Mat R m) (r : Fin m) (v w : Fin m → R),
        F (updateRow M r (fun j => CRing.add (v j) (w j))) =
        CRing.add (F (updateRow M r v)) (F (updateRow M r w))) →
      (∀ (M : Mat R m) (r : Fin m) (c : R) (v : Fin m → R),
        F (updateRow M r (fun j => CRing.mul c (v j))) = CRing.mul c (F (updateRow M r v))) →
      (∀ (M : Mat R m) (a b : Fin m), a ≠ b → (∀ j, M a j = M b j) → F M = CRing.zero) →
      ∀ (M : Mat R m), F M = CRing.mul (det M) (F (id m)) by
    have hF := huniq (fun M => det (mul M B))
      (fun M r v w => by
        have h1 : mul (updateRow M r (fun j => CRing.add (v j) (w j))) B =
                  updateRow (mul M B) r (fun j => CRing.add (CRing.finSum (fun k => CRing.mul (v k) (B k j)))
                                                            (CRing.finSum (fun k => CRing.mul (w k) (B k j)))) := by
          apply ext; intro i j; simp only [mul, updateRow]
          by_cases hi : i = r
          · subst hi; simp only [ite_true, ← CRing.finSum_add]
            apply CRing.finSum_congr; intro k; exact CRing.right_distrib _ _ _
          · simp [hi]
        have h2 : ∀ u : Fin m → R, mul (updateRow M r u) B =
                  updateRow (mul M B) r (fun j => CRing.finSum (fun k => CRing.mul (u k) (B k j))) := by
          intro u; apply ext; intro i j; simp only [mul, updateRow]
          by_cases hi : i = r <;> simp [hi]
        rw [h1, det_updateRow_add, h2 v, h2 w])
      (fun M r c v => by
        have h1 : mul (updateRow M r (fun j => CRing.mul c (v j))) B =
                  updateRow (mul M B) r (fun j => CRing.mul c (CRing.finSum (fun k => CRing.mul (v k) (B k j)))) := by
          apply ext; intro i j; simp only [mul, updateRow]
          by_cases hi : i = r
          · subst hi; simp only [ite_true, CRing.finSum_mul_left]
            apply CRing.finSum_congr; intro k; exact CRing.mul_assoc _ _ _
          · simp [hi]
        have h2 : mul (updateRow M r v) B =
                  updateRow (mul M B) r (fun j => CRing.finSum (fun k => CRing.mul (v k) (B k j))) := by
          apply ext; intro i j; simp only [mul, updateRow]
          by_cases hi : i = r <;> simp [hi]
        rw [h1, det_updateRow_scale, h2])
      (fun M a b hab heq => by
        apply det_eq_rows_zero (mul M B) a b hab
        intro j; simp only [mul]
        apply CRing.finSum_congr; intro k; rw [heq k])
      A
    rw [id_mul] at hF
    exact hF
  -- Now prove uniqueness of alternating multilinear forms by induction on m!
  clear A B
  induction m with
  | zero =>
    intro F _ _ _ M
    have hM : M = id 0 := ext fun i => Fin.elim0 i
    rw [hM, det, CRing.one_mul]
  | succ m ih =>
    intro F hadd hscale halt M
    -- Helper: F vanishes on zero row
    have hzero : ∀ (M' : Mat R (m + 1)) (r : Fin (m + 1)),
        F (updateRow M' r (fun _ => CRing.zero)) = CRing.zero := by
      intro M' r
      have h : (fun _ : Fin (m + 1) => (CRing.zero : R)) = (fun j => CRing.mul CRing.zero (M' r j)) := by
        funext j; exact (CRing.zero_mul _).symm
      rw [h, hscale, CRing.zero_mul]
    -- Helper: F distributes over finSum in a row
    have hfinSum : ∀ (M' : Mat R (m + 1)) (r : Fin (m + 1)) (n : Nat) (f : Fin n → Fin (m + 1) → R),
        F (updateRow M' r (fun j => CRing.finSum (fun k => f k j))) =
        CRing.finSum (fun k => F (updateRow M' r (f k))) := by
      intro M' r n f
      induction n with
      | zero => simp only [CRing.finSum]; exact hzero M' r
      | succ n ihn => simp only [CRing.finSum]; rw [hadd, ihn (fun k => f k.castSucc)]
    -- Helper: swapping two rows negates F
    have hswap : ∀ (M' : Mat R (m + 1)) (a b : Fin (m + 1)), a ≠ b →
        F (fun i => M' (swapFin a b i)) = CRing.neg (F M') := by
      intro M' a b hab
      let v1 := M' a; let v2 := M' b
      let B := updateRow (updateRow M' a (fun j => CRing.add (v1 j) (v2 j))) b (fun j => CRing.add (v1 j) (v2 j))
      have hB0 : F B = CRing.zero := halt B a b hab (fun j => by simp [B, updateRow, hab])
      have hcomm : ∀ (u w : Fin (m + 1) → R),
          updateRow (updateRow M' a u) b w = updateRow (updateRow M' b w) a u := by
        intro u w; apply ext; intro i j; simp only [updateRow]
        by_cases h2 : i = b
        · subst h2; simp [Ne.symm hab]
        · simp [h2]
      dsimp [B] at hB0
      rw [hadd, hcomm _ v1, hadd, hcomm _ v2, hadd] at hB0
      have hz1 : F (updateRow (updateRow M' b v1) a v1) = CRing.zero :=
        halt _ a b hab (fun j => by simp [updateRow, hab])
      have hz2 : F (updateRow (updateRow M' b v2) a v2) = CRing.zero :=
        halt _ a b hab (fun j => by simp [updateRow, hab])
      have ha1 : updateRow (updateRow M' b v2) a v1 = M' := by
        apply ext; intro i j; simp only [updateRow]
        by_cases h1 : i = a
        · subst h1; simp [v1]
        · by_cases h2 : i = b
          · subst h2; simp [h1, v2]
          · simp [h1, h2]
      have ha2 : updateRow (updateRow M' b v1) a v2 = fun i => M' (swapFin a b i) := by
        apply ext; intro i j; simp only [updateRow, swapFin]
        by_cases h1 : i = a
        · subst h1; simp [v2]
        · by_cases h2 : i = b
          · subst h2; simp [h1, v1]
          · simp [h1, h2]
      rw [hz1, hz2, ha1, ha2, CRing.zero_add, CRing.add_zero, CRing.add_comm] at hB0
      exact (CRing.neg_eq_of_add_eq_zero hB0).symm
    -- Expand row 0 of M in standard basis e_j: M 0 = ∑_j M 0 j * e_j
    let e : Fin (m + 1) → Fin (m + 1) → R := fun j k => if k = j then CRing.one else CRing.zero
    have hrow0 : M = updateRow M ⟨0, Nat.zero_lt_succ m⟩
        (fun k => CRing.finSum (fun j => CRing.mul (M ⟨0, Nat.zero_lt_succ m⟩ j) (e j k))) := by
      apply ext; intro i k; simp only [updateRow]
      by_cases hi : i = ⟨0, Nat.zero_lt_succ m⟩
      · rw [hi]; simp only [ite_true]
        have hf : (fun j : Fin (m + 1) => CRing.mul (M ⟨0, Nat.zero_lt_succ m⟩ j) (e j k))
                = (fun j : Fin (m + 1) => if j = k then M ⟨0, Nat.zero_lt_succ m⟩ k else CRing.zero) := by
          funext j; dsimp [e]
          by_cases hjk : j = k
          · subst hjk; simp [CRing.mul_one]
          · have : k ≠ j := Ne.symm hjk; simp [hjk, this, CRing.mul_zero]
        rw [hf, CRing.finSum_single]
      · simp only [hi, ite_false]
    conv => lhs; rw [hrow0]
    rw [hfinSum]
    simp only [det, CRing.finSum_mul_right]
    apply CRing.finSum_congr; intro j
    rw [hscale]
    -- Now show F (updateRow M 0 (e j)) = signPow j.val * det (minor M 0 j) * F (id (m+1))!
    -- First, adding a multiple of row 0 (= e j) to any row i > 0 doesn't change F!
    -- So we can zero out column j in all rows i > 0!
    let embed : Fin (m + 1) → Mat R m → Mat R (m + 1) := fun j N i k =>
      if hi : i = ⟨0, Nat.zero_lt_succ m⟩ then e j k
      else if hk : k = j then CRing.zero
      else N ⟨i.val - 1, by have := Fin.val_ne_of_ne hi; omega⟩
             ⟨if k.val < j.val then k.val else k.val - 1, by
               have := Fin.val_ne_of_ne hk; split <;> omega⟩
    have hclear : F (updateRow M ⟨0, Nat.zero_lt_succ m⟩ (e j)) =
                  F (embed j (minor M ⟨0, Nat.zero_lt_succ m⟩ j)) := by
      have hclear_one : ∀ (X : Mat R (m + 1)) (r : Fin (m + 1)),
          r ≠ ⟨0, Nat.zero_lt_succ m⟩ → X ⟨0, Nat.zero_lt_succ m⟩ = e j →
          F X = F (updateRow X r (fun k => CRing.sub (X r k) (CRing.mul (X r j) (e j k)))) := by
        intro X r hr hX0
        have hadd' := hadd X r (X r) (fun k => CRing.neg (CRing.mul (X r j) (e j k)))
        have hupdX : updateRow X r (X r) = X := by
          apply ext; intro i k; simp only [updateRow]
          by_cases h : i = r
          · subst h; simp
          · simp [h]
        have hneg0 : F (updateRow X r (fun k => CRing.neg (CRing.mul (X r j) (e j k)))) = CRing.zero := by
          have hfn : (fun k => CRing.neg (CRing.mul (X r j) (e j k)))
                   = (fun k => CRing.mul (CRing.neg (X r j)) (e j k)) := by
            funext k; exact (CRing.neg_mul _ _).symm
          rw [hfn, hscale]
          have heq0 : F (updateRow X r (e j)) = CRing.zero := by
            apply halt _ ⟨0, Nat.zero_lt_succ m⟩ r (Ne.symm hr)
            intro k; simp only [updateRow, Ne.symm hr, ite_false, ite_true]
            exact congrFun hX0 k
          rw [heq0, CRing.mul_zero]
        rw [hupdX, hneg0, CRing.add_zero] at hadd'
        exact hadd'.symm
      let cleared (t : Nat) : Mat R (m + 1) := fun i k =>
        if i = ⟨0, Nat.zero_lt_succ m⟩ then e j k
        else if i.val ≤ t ∧ k = j then CRing.zero
        else M i k
      have hcl : ∀ t, t ≤ m → F (cleared 0) = F (cleared t) := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht
          rw [iht (by omega)]
          let r : Fin (m + 1) := ⟨t + 1, by omega⟩
          have hr : r ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => Nat.succ_ne_zero t (congrArg Fin.val h)
          have h0 : cleared t ⟨0, Nat.zero_lt_succ m⟩ = e j := by funext k; simp [cleared]
          rw [hclear_one (cleared t) r hr h0]
          congr 1; apply ext; intro i k
          simp only [updateRow, cleared]
          by_cases hir : i = r
          · subst hir
            have hne0 : r ≠ ⟨0, Nat.zero_lt_succ m⟩ := hr
            have hle : r.val ≤ t + 1 := Nat.le_refl _
            have hnotle : ¬ (r.val ≤ t) := by dsimp [r]; omega
            simp only [hne0, hle, hnotle, ite_false, ite_true, true_and, false_and]
            by_cases hkj : k = j
            · subst hkj; simp [e, CRing.mul_one, CRing.sub_self]
            · simp [e, hkj, CRing.mul_zero, CRing.sub_zero]
          · by_cases hi0 : i = ⟨0, Nat.zero_lt_succ m⟩
            · rw [hi0]; simp only [Ne.symm hr, ite_false, ite_true]
            · have hiff : (i.val ≤ t) ↔ (i.val ≤ t + 1) := by
                have hne : i.val ≠ t + 1 := fun h => hir (Fin.ext h)
                omega
              simp only [hir, hi0, hiff, ite_false]
      have h0eq : updateRow M ⟨0, Nat.zero_lt_succ m⟩ (e j) = cleared 0 := by
        apply ext; intro i k; simp only [updateRow, cleared]
        by_cases hi0 : i = ⟨0, Nat.zero_lt_succ m⟩
        · rw [hi0]; simp only [ite_true]
        · have hne0 : i.val ≠ 0 := Fin.val_ne_of_ne hi0
          have : ¬ (i.val ≤ 0) := by omega
          simp only [hi0, this, false_and, ite_false]
      have hmeq : cleared m = embed j (minor M ⟨0, Nat.zero_lt_succ m⟩ j) := by
        apply ext; intro i k; simp only [cleared, embed, minor]
        by_cases hi0 : i = ⟨0, Nat.zero_lt_succ m⟩
        · rw [hi0]; simp only [dite_true, ite_true]
        · have hne0 : i.val ≠ 0 := Fin.val_ne_of_ne hi0
          have hle : i.val ≤ m := Nat.le_of_lt_succ i.isLt
          simp only [hi0, hle, true_and, dite_false, ite_false]
          by_cases hkj : k = j
          · rw [hkj]; simp only [dite_true, ite_true]
          · have hnek : k.val ≠ j.val := Fin.val_ne_of_ne hkj
            simp only [hkj, dite_false, ite_false]
            congr 1
            · unfold skipIdx; have : ¬ (i.val - 1 < 0) := Nat.not_lt_zero _
              simp only [this, ite_false]; apply Fin.ext; simp only [Fin.val_succ]; omega
            · unfold skipIdx
              by_cases hlt : k.val < j.val
              · simp only [hlt, ite_true]; apply Fin.ext; rfl
              · have hge : ¬ (k.val - 1 < j.val) := by omega
                simp only [hlt, hge, ite_false]; apply Fin.ext; simp only [Fin.val_succ]; omega
      rw [h0eq, hcl m (Nat.le_refl m), hmeq]
    rw [hclear]
    -- Now G(N) := F(embed j N) is an alternating multilinear form on Mat R m!
    have hG := ih (fun N => F (embed j N))
      (fun N r v w => by
        have h1 : ∀ u : Fin m → R,
            embed j (updateRow N r u) =
            updateRow (embed j N) r.succ (fun k =>
              if hk : k = j then CRing.zero
              else u ⟨if k.val < j.val then k.val else k.val - 1, by
                have := Fin.val_ne_of_ne hk; split <;> omega⟩) := by
          intro u; apply ext; intro i k
          simp only [embed, updateRow]
          by_cases hi0 : i = ⟨0, Nat.zero_lt_succ m⟩
          · rw [hi0]
            have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ r.succ := fun h => Nat.succ_ne_zero r.val (congrArg Fin.val h).symm
            simp only [hne, dite_true, ite_false]
          · have hne0 : i.val ≠ 0 := Fin.val_ne_of_ne hi0
            simp only [hi0, dite_false]
            by_cases hir : i = r.succ
            · subst hir
              have hval : (⟨r.succ.val - 1, by omega⟩ : Fin m) = r := Fin.ext (by simp)
              simp only [ite_true, hval]
            · have hne : (⟨i.val - 1, by omega⟩ : Fin m) ≠ r := by
                intro h; apply hir; apply Fin.ext
                have h1 := congrArg Fin.val h; simp only at h1; simp only [Fin.val_succ]; omega
              simp only [hir, hne, ite_false]
        rw [h1, h1, h1]
        have hsum_fn : (fun k : Fin (m + 1) =>
            if hk : k = j then CRing.zero
            else CRing.add (v ⟨if k.val < j.val then k.val else k.val - 1, by have := Fin.val_ne_of_ne hk; split <;> omega⟩)
                           (w ⟨if k.val < j.val then k.val else k.val - 1, by have := Fin.val_ne_of_ne hk; split <;> omega⟩))
          = (fun k : Fin (m + 1) =>
            CRing.add (if hk : k = j then CRing.zero
                       else v ⟨if k.val < j.val then k.val else k.val - 1, by have := Fin.val_ne_of_ne hk; split <;> omega⟩)
                      (if hk : k = j then CRing.zero
                       else w ⟨if k.val < j.val then k.val else k.val - 1, by have := Fin.val_ne_of_ne hk; split <;> omega⟩)) := by
          funext k; by_cases hk : k = j <;> simp [hk, CRing.add_zero]
        rw [hsum_fn, hadd])
      (fun N r c v => by
        have h1 : ∀ u : Fin m → R,
            embed j (updateRow N r u) =
            updateRow (embed j N) r.succ (fun k =>
              if hk : k = j then CRing.zero
              else u ⟨if k.val < j.val then k.val else k.val - 1, by
                have := Fin.val_ne_of_ne hk; split <;> omega⟩) := by
          intro u; apply ext; intro i k
          simp only [embed, updateRow]
          by_cases hi0 : i = ⟨0, Nat.zero_lt_succ m⟩
          · rw [hi0]
            have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ r.succ := fun h => Nat.succ_ne_zero r.val (congrArg Fin.val h).symm
            simp only [hne, dite_true, ite_false]
          · have hne0 : i.val ≠ 0 := Fin.val_ne_of_ne hi0
            simp only [hi0, dite_false]
            by_cases hir : i = r.succ
            · subst hir
              have hval : (⟨r.succ.val - 1, by omega⟩ : Fin m) = r := Fin.ext (by simp)
              simp only [ite_true, hval]
            · have hne : (⟨i.val - 1, by omega⟩ : Fin m) ≠ r := by
                intro h; apply hir; apply Fin.ext
                have h1 := congrArg Fin.val h; simp only at h1; simp only [Fin.val_succ]; omega
              simp only [hir, hne, ite_false]
        rw [h1, h1]
        have hsc_fn : (fun k : Fin (m + 1) =>
            if hk : k = j then CRing.zero
            else CRing.mul c (v ⟨if k.val < j.val then k.val else k.val - 1, by have := Fin.val_ne_of_ne hk; split <;> omega⟩))
          = (fun k : Fin (m + 1) =>
            CRing.mul c (if hk : k = j then CRing.zero
                         else v ⟨if k.val < j.val then k.val else k.val - 1, by have := Fin.val_ne_of_ne hk; split <;> omega⟩)) := by
          funext k; by_cases hk : k = j <;> simp [hk, CRing.mul_zero]
        rw [hsc_fn, hscale])
      (fun N a b hab heq => by
        apply halt (embed j N) a.succ b.succ (fun h => hab (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))
        intro k
        have ha0 : a.succ ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => Nat.succ_ne_zero a.val (congrArg Fin.val h)
        have hb0 : b.succ ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => Nat.succ_ne_zero b.val (congrArg Fin.val h)
        simp only [embed, ha0, hb0, dite_false]
        by_cases hkj : k = j
        · simp [hkj]
        · simp only [hkj, dite_false]
          have ha' : (⟨a.succ.val - 1, by omega⟩ : Fin m) = a := Fin.ext (by simp)
          have hb' : (⟨b.succ.val - 1, by omega⟩ : Fin m) = b := Fin.ext (by simp)
          rw [ha', hb']; exact heq _)
      (minor M ⟨0, Nat.zero_lt_succ m⟩ j)
    rw [hG]
    -- Finally, show F (embed j (id m)) = signPow j.val * F (id (m+1))!
    -- embed j (id m) is obtained from id (m+1) by moving row j to row 0 via j.val adjacent swaps!
    have hperm_id : F (embed j (id m)) = CRing.mul (signPow j.val) (F (id (m + 1))) := by
      -- For 0 ≤ t ≤ j.val, define M_t obtained by moving row 0 down to position t
      -- Better: prove by induction on t := j.val:
      -- Let P(t) (t ≤ j.val) be the matrix whose rows 0..t-1 are e_0..e_{t-1}, row t is e_j,
      -- rows t+1..j are e_t..e_{j-1}, rows j+1..m are e_{j+1}..e_m!
      -- At t = 0: P(0) = embed j (id m)!
      -- At t = j.val: P(j.val) = id (m + 1)!
      -- Step t -> t + 1 swaps rows t and t + 1, negating F!
      let P (t : Nat) : Mat R (m + 1) := fun i k =>
        if i.val < t then e i k
        else if i.val = t then e j k
        else if i.val ≤ j.val then e ⟨i.val - 1, by omega⟩ k
        else e i k
      have hP0 : P 0 = embed j (id m) := by
        apply ext; intro i k
        simp only [P, embed, id]
        by_cases hi0 : i = ⟨0, Nat.zero_lt_succ m⟩
        · rw [hi0]; simp only [dite_true, Nat.not_lt_zero, ite_false, ite_true]
        · have hne0 : i.val ≠ 0 := Fin.val_ne_of_ne hi0
          have hnotlt : ¬ (i.val < 0) := Nat.not_lt_zero _
          simp only [hi0, hne0, hnotlt, dite_false, ite_false]
          by_cases hkj : k = j
          · rw [hkj]
            simp only [dite_true, e]
            by_cases hle : i.val ≤ j.val
            · simp only [hle, ite_true]
              have hne : j ≠ ⟨i.val - 1, by omega⟩ := fun h => by
                have h1 := congrArg Fin.val h; simp only at h1; omega
              simp only [hne, ite_false]
            · simp only [hle, ite_false]
              have hne : j ≠ i := fun h => by rw [h] at hle; exact hle (Nat.le_refl _)
              simp only [hne, ite_false]
          · simp only [hkj, dite_false, e]
            by_cases hle : i.val ≤ j.val
            · simp only [hle, ite_true]
              by_cases hklt : k.val < j.val
              · simp only [hklt, ite_true]
                by_cases heq : k.val = i.val - 1
                · have h1 : k = ⟨i.val - 1, by omega⟩ := Fin.ext heq
                  have h2 : (⟨i.val - 1, by omega⟩ : Fin m) = ⟨k.val, by omega⟩ := Fin.ext heq.symm
                  simp only [h1, h2, ite_true]
                · have h1 : k ≠ ⟨i.val - 1, by omega⟩ := fun h => heq (congrArg Fin.val h)
                  have h2 : (⟨i.val - 1, by omega⟩ : Fin m) ≠ ⟨k.val, by omega⟩ := fun h => heq (congrArg Fin.val h).symm
                  simp only [h1, h2, ite_false]
              · simp only [hklt, ite_false]
                have hnek : k.val ≠ j.val := Fin.val_ne_of_ne hkj
                have h1 : k ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp only at this; omega
                have h2 : (⟨i.val - 1, by omega⟩ : Fin m) ≠ ⟨k.val - 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; simp only at this; omega
                simp only [h1, h2, ite_false]
            · simp only [hle, ite_false]
              by_cases hklt : k.val < j.val
              · simp only [hklt, ite_true]
                have h1 : k ≠ i := fun h => by subst h; omega
                have h2 : (⟨i.val - 1, by omega⟩ : Fin m) ≠ ⟨k.val, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; simp only at this; omega
                simp only [h1, h2, ite_false]
              · simp only [hklt, ite_false]
                have hnek : k.val ≠ j.val := Fin.val_ne_of_ne hkj
                by_cases heq : k = i
                · subst heq
                  have h2 : (⟨k.val - 1, by omega⟩ : Fin m) = ⟨k.val - 1, by omega⟩ := rfl
                  simp only [ite_true]
                · have h2 : (⟨i.val - 1, by omega⟩ : Fin m) ≠ ⟨k.val - 1, by omega⟩ := by
                    intro h; apply heq; apply Fin.ext; have := congrArg Fin.val h; simp only at this; omega
                  simp only [heq, h2, ite_false]
      have hPj : P j.val = id (m + 1) := by
        apply ext; intro i k; simp only [P, id, e]
        by_cases h1 : i.val < j.val
        · simp [h1, eq_comm]
        · by_cases h2 : i.val = j.val
          · have hij : i = j := Fin.ext h2
            subst hij; simp [h1, eq_comm]
          · have h3 : ¬ (i.val ≤ j.val) := by omega
            simp [h1, h2, h3, eq_comm]
      have hstep_P : ∀ t, t ≤ j.val → F (P 0) = CRing.mul (signPow t) (F (P t)) := by
        intro t
        induction t with
        | zero => intro _; simp [signPow, CRing.one_mul]
        | succ t iht =>
          intro ht
          rw [iht (by omega)]
          let a : Fin (m + 1) := ⟨t, by omega⟩
          let b : Fin (m + 1) := ⟨t + 1, by omega⟩
          have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
          have hsw_eq : P (t + 1) = fun i => P t (swapFin a b i) := by
            apply ext; intro i k; simp only [P, swapFin]
            by_cases hia : i = a
            · subst hia
              have h1 : t < t + 1 := Nat.lt_succ_self t
              have h2 : ¬ (t + 1 < t) := by omega
              have h3 : t + 1 ≠ t := by omega
              have h4 : t + 1 ≤ j.val := ht
              simp only [a, b, h1, h2, h3, h4, ite_true, ite_false]
              congr 1
            · by_cases hib : i = b
              · subst hib
                have h1 : ¬ (t + 1 < t + 1) := Nat.lt_irrefl _
                have h2 : ¬ (t < t) := Nat.lt_irrefl _
                simp only [a, b, hia, h1, h2, ite_true, ite_false]
              · have hne1 : i.val ≠ t := fun h => hia (Fin.ext h)
                have hne2 : i.val ≠ t + 1 := fun h => hib (Fin.ext h)
                have hiff : (i.val < t + 1) ↔ (i.val < t) := by omega
                simp [hia, hib, hne1, hne2, hiff]
          rw [hsw_eq, hswap (P t) a b hab, signPow_succ, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg]
      rw [← hP0, hstep_P j.val (Nat.le_refl _), hPj]
    rw [hperm_id]
    have hmul4 : ∀ a b c d : R,
        CRing.mul a (CRing.mul b (CRing.mul c d)) = CRing.mul c (CRing.mul a (CRing.mul b d)) := by
      intro a b c d
      rw [← CRing.mul_assoc b c d, CRing.mul_comm b c, CRing.mul_assoc c b d,
          ← CRing.mul_assoc a c, CRing.mul_comm a c, CRing.mul_assoc c a]
    rw [CRing.mul_assoc, CRing.mul_assoc]
    exact hmul4 _ _ _ _

/-! Block-diagonal matrices, Kronecker `A ⊗ I_k`, and Characteristic Polynomials -/

def blockDiag {a b : Nat} (A : Mat R a) (B : Mat R b) : Mat R (a + b) :=
  fun i j =>
    if hi : i.val < a then
      if hj : j.val < a then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else CRing.zero
    else
      if hj : j.val < a then CRing.zero else B ⟨i.val - a, by omega⟩ ⟨j.val - a, by omega⟩

theorem det_blockDiag {a b : Nat} (A : Mat R a) (B : Mat R b) :
    det (blockDiag A B) = CRing.mul (det A) (det B) := by
  induction a with
  | zero =>
    have hEq : ∀ {m1 m2 : Nat} (hm : m1 = m2) (M : Mat R m1) (N : Mat R m2),
        (∀ i j, M i j = N ⟨i.val, hm ▸ i.isLt⟩ ⟨j.val, hm ▸ j.isLt⟩) → det M = det N := by
      intro m1 m2 hm M N hMN; subst hm; rw [ext hMN]
    rw [det, CRing.one_mul]
    exact hEq (Nat.zero_add b) (blockDiag A B) B (fun i j => by
      simp only [blockDiag, Nat.not_lt_zero, dite_false, Nat.sub_zero])
  | succ a ih =>
    -- Expand det (blockDiag A B) along row 0
    have hsucc_eq : a + 1 + b = (a + b) + 1 := by omega
    -- Helper: det is invariant under cast of dimension `m1 = m2`
    have hdet_cast : ∀ {m1 m2 : Nat} (hm : m1 = m2) (M : Mat R m1) (N : Mat R m2),
        (∀ (i j : Fin m1), M i j = N ⟨i.val, hm ▸ i.isLt⟩ ⟨j.val, hm ▸ j.isLt⟩) → det M = det N := by
      intro m1 m2 hm M N hMN
      subst hm
      have : M = N := ext fun i j => hMN i j
      rw [this]
    -- Cast blockDiag A B to size (a + b) + 1
    let M : Mat R ((a + b) + 1) := fun i j => blockDiag A B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have hM_det : det (blockDiag A B) = det M := by
      apply hdet_cast hsucc_eq (blockDiag A B) M
      intro i j; rfl
    rw [hM_det]
    rw [det, det, CRing.finSum_mul_right]
    -- Split sum over Fin ((a + b) + 1) into j < a + 1 and j ≥ a + 1 (which are 0!)
    have hpad_sum : ∀ (k len : Nat) (hkle : k ≤ len) (f : Fin len → R),
        (∀ j : Fin len, k ≤ j.val → f j = CRing.zero) →
        CRing.finSum f = CRing.finSum (n := k) (fun j => f ⟨j.val, by omega⟩) := by
      intro k len hkle f hf
      induction len with
      | zero =>
        have hk : k = 0 := Nat.eq_zero_of_le_zero hkle
        subst hk; rfl
      | succ len ihlen =>
        by_cases hkl : k ≤ len
        · simp only [CRing.finSum]
          rw [hf (Fin.last len) hkl, CRing.add_zero]
          exact ihlen hkl (fun j => f j.castSucc) (fun j hj => hf j.castSucc hj)
        · have hk : k = len + 1 := by omega
          subst hk; rfl
    rw [hpad_sum (a + 1) ((a + b) + 1) (by omega) _ (fun j hj => by
      have h0lt : 0 < a + 1 := Nat.zero_lt_succ a
      have hnot : ¬ (j.val < a + 1) := by omega
      simp only [M, blockDiag, h0lt, hnot, dite_true, dite_false, CRing.zero_mul, CRing.mul_zero])]
    apply CRing.finSum_congr; intro j
    have h0lt : 0 < a + 1 := Nat.zero_lt_succ a
    have hjlt : j.val < a + 1 := j.isLt
    have hA0j : M ⟨0, Nat.zero_lt_succ (a + b)⟩ ⟨j.val, by omega⟩ = A ⟨0, h0lt⟩ j := by
      simp only [M, blockDiag, h0lt, hjlt, dite_true]
    have hmin_eq : minor M ⟨0, Nat.zero_lt_succ (a + b)⟩ ⟨j.val, by omega⟩ =
                   blockDiag (minor A ⟨0, h0lt⟩ j) B := by
      apply ext; intro r c
      simp only [minor, M, blockDiag, skipIdx]
      have hr0 : ¬ (r.val < 0) := Nat.not_lt_zero _
      simp only [hr0, ite_false]
      by_cases hra : r.val < a
      · have hr1 : r.succ.val < a + 1 := Nat.succ_lt_succ hra
        simp only [hra, hr1, dite_true]
        by_cases hca : c.val < a
        · by_cases hcj : c.val < j.val
          · have hc1 : c.castSucc.val < a + 1 := Nat.lt_succ_of_lt hca
            simp only [hca, hcj, hc1, ite_true, dite_true]; rfl
          · have hc1 : c.succ.val < a + 1 := Nat.succ_lt_succ hca
            simp only [hca, hcj, hc1, ite_false, dite_true]; rfl
        · have hnotcj : ¬ (c.val < j.val) := by omega
          have hnotc1 : ¬ (c.succ.val < a + 1) := by simp; omega
          simp only [hca, hnotcj, hnotc1, ite_false, dite_false]
      · have hr1 : ¬ (r.succ.val < a + 1) := by simp; omega
        simp only [hra, hr1, dite_false]
        by_cases hca : c.val < a
        · by_cases hcj : c.val < j.val
          · have hc1 : c.castSucc.val < a + 1 := Nat.lt_succ_of_lt hca
            simp only [hca, hcj, hc1, ite_true, dite_true]
          · have hc1 : c.succ.val < a + 1 := Nat.succ_lt_succ hca
            simp only [hca, hcj, hc1, ite_false, dite_true]
        · have hnotcj : ¬ (c.val < j.val) := by omega
          have hnotc1 : ¬ (c.succ.val < a + 1) := by simp; omega
          simp only [hca, hnotcj, hnotc1, ite_false, dite_false]
          congr 1
          · apply Fin.ext; simp only [Fin.val_succ]; omega
          · apply Fin.ext; simp only [Fin.val_succ]; omega
    rw [hA0j, hmin_eq, ih (minor A ⟨0, h0lt⟩ j)]
    rw [CRing.mul_assoc (signPow j.val), CRing.mul_assoc (A ⟨0, h0lt⟩ j)]

/-- Block-diagonal repetition `A ⊗ I_k` of size `k * d`. -/
def kronId {d : Nat} (A : Mat R d) : (k : Nat) → Mat R (k * d)
  | 0 => fun i => False.elim (by have h := i.isLt; simp only [Nat.zero_mul] at h; exact Nat.not_lt_zero _ h)
  | k + 1 =>
    fun i j => blockDiag (kronId A k) A ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.succ_mul k d)⟩
                                        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.succ_mul k d)⟩

theorem det_kronId {d : Nat} (A : Mat R d) (k : Nat) :
    det (kronId A k) = CRing.pow (det A) k := by
  have hdet_cast : ∀ {m1 m2 : Nat} (h : m1 = m2) (M : Mat R m1) (N : Mat R m2),
      (∀ i j, M i j = N ⟨i.val, h ▸ i.isLt⟩ ⟨j.val, h ▸ j.isLt⟩) → det M = det N := by
    intro m1 m2 h M N hMN; subst h; rw [ext hMN]
  induction k with
  | zero =>
    rw [CRing.pow]
    exact hdet_cast (Nat.zero_mul d) (kronId A 0) (id 0)
      (fun i => False.elim (by have h := i.isLt; simp only [Nat.zero_mul] at h; exact Nat.not_lt_zero _ h))
  | succ k ih =>
    have hcast : det (kronId A (k + 1)) = det (blockDiag (kronId A k) A) :=
      hdet_cast (Nat.succ_mul k d) (kronId A (k + 1)) (blockDiag (kronId A k) A) (fun _ _ => rfl)
    rw [hcast, det_blockDiag, ih, CRing.pow]

/-! Characteristic polynomial `charPoly A = det(X·I - A)` -/

def charMat {m : Nat} (A : Mat R m) : Mat (Poly R) m :=
  fun i j =>
    if i = j then Poly.add Poly.X (Poly.const (CRing.neg (A i i)))
    else Poly.const (CRing.neg (A i j))

def charPoly {m : Nat} (A : Mat R m) : Poly R := det (charMat A)

/-- Embed a scalar matrix into `Mat (Poly R) m` via `Poly.const`. -/
def constMat {m : Nat} (A : Mat R m) : Mat (Poly R) m :=
  fun i j => Poly.const (A i j)

theorem constMat_mul {m : Nat} (A B : Mat R m) :
    mul (constMat A) (constMat B) = constMat (mul A B) := by
  apply ext; intro i j
  apply Poly.ext; intro n
  simp only [mul, constMat]
  have hsum : ∀ (k : Nat) (f : Fin k → R),
      (CRing.finSum (R := Poly R) (fun t => Poly.const (f t))).coeff n =
      if n = 0 then CRing.finSum f else CRing.zero := by
    intro k f
    induction k with
    | zero => by_cases hn : n = 0 <;> simp [CRing.finSum, hn, CRing.zero, Poly.zero]
    | succ k ih =>
      show CRing.add ((CRing.finSum (R := Poly R) (fun t : Fin k => Poly.const (f t.castSucc))).coeff n)
                     ((Poly.const (f (Fin.last k))).coeff n) = _
      rw [ih (fun t => f t.castSucc)]
      by_cases hn : n = 0
      · simp [hn, CRing.finSum, Poly.const]
      · simp [hn, Poly.const, CRing.add_zero]
  have hterm : (fun k : Fin m => CRing.mul (Poly.const (A i k)) (Poly.const (B k j)))
             = (fun k : Fin m => Poly.const (CRing.mul (A i k) (B k j))) := by
    funext k; apply Poly.ext; intro t
    show (Poly.mul (Poly.const (A i k)) (Poly.const (B k j))).coeff t = (Poly.const (CRing.mul (A i k) (B k j))).coeff t
    simp only [Poly.mul, Poly.const]
    cases t with
    | zero => simp [CRing.finSum, CRing.zero_add]
    | succ t' =>
      simp only [Nat.succ_ne_zero, ite_false]
      rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun u => by
        by_cases hu : u.val = 0
        · simp [hu, CRing.mul_zero]
        · simp [hu, CRing.zero_mul])]
      exact CRing.finSum_zero
  rw [hterm, hsum]; rfl

theorem constMat_id (m : Nat) : constMat (id (R := R) m) = id (R := Poly R) m := by
  apply ext; intro i j
  apply Poly.ext; intro n
  by_cases hij : i = j
  · subst hij; by_cases hn : n = 0 <;> simp [constMat, id, Poly.const, CRing.one, Poly.one, hn]
  · simp [constMat, id, hij, Poly.const, CRing.zero, Poly.zero]

theorem charMat_similar {m : Nat} (A P Q : Mat R m) (hPQ : mul P Q = id m) :
    mul (constMat P) (mul (charMat A) (constMat Q)) = charMat (mul P (mul A Q)) := by
  -- charMat A = X·I - constMat A, so P * (X·I - A) * Q = X·(P*Q) - P*A*Q = X·I - P*A*Q!
  have hchar_split : ∀ (M : Mat R m),
      charMat M = add (scale Poly.X (id (R := Poly R) m)) (neg (constMat M)) := by
    intro M; apply ext; intro i j
    apply Poly.ext; intro n
    simp only [charMat, add, scale, id, neg, constMat]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      show CRing.add ((Poly.X (R := R)).coeff n) ((Poly.const (CRing.neg (M i i))).coeff n) =
           CRing.add ((CRing.mul (Poly.X (R := R)) CRing.one).coeff n) (CRing.neg ((Poly.const (M i i)).coeff n))
      rw [CRing.mul_one]
      by_cases hn : n = 0 <;> simp [Poly.const, hn, CRing.neg_zero]
    · simp only [hij, ite_false]
      show (Poly.const (CRing.neg (M i j))).coeff n =
           CRing.add ((CRing.mul (Poly.X (R := R)) CRing.zero).coeff n) (CRing.neg ((Poly.const (M i j)).coeff n))
      rw [CRing.mul_zero]
      show (if n = 0 then CRing.neg (M i j) else CRing.zero) =
           CRing.add CRing.zero (CRing.neg (if n = 0 then M i j else CRing.zero))
      rw [CRing.zero_add]
      by_cases hn : n = 0 <;> simp [hn, CRing.neg_zero]
  rw [hchar_split A, hchar_split (mul P (mul A Q))]
  rw [add_mul, mul_add]
  have h1 : mul (constMat P) (mul (scale Poly.X (id (R := Poly R) m)) (constMat Q))
          = scale Poly.X (id (R := Poly R) m) := by
    rw [scale_mul, mul_scale, id_mul, constMat_mul, hPQ, constMat_id]
  have h2 : mul (constMat P) (mul (neg (constMat A)) (constMat Q))
          = neg (constMat (mul P (mul A Q))) := by
    have hneg : ∀ (X : Mat (Poly R) m), neg X = scale (CRing.neg CRing.one) X := by
      intro X; apply ext; intro i j; exact (CRing.neg_one_mul _).symm
    rw [hneg (constMat A), hneg (constMat (mul P (mul A Q))), scale_mul, mul_scale,
        constMat_mul, constMat_mul]
  rw [h1, h2]

theorem charPoly_similar {m : Nat} (A P Q : Mat R m) (hPQ : mul P Q = id m) :
    charPoly (mul P (mul A Q)) = charPoly A := by
  unfold charPoly
  rw [← charMat_similar A P Q hPQ, det_mul, det_mul]
  rw [CRing.mul_comm (det (charMat A)) (det (constMat Q)), ← CRing.mul_assoc,
      ← det_mul, constMat_mul, hPQ, constMat_id, det_id, CRing.one_mul]

theorem charPoly_kronId {d : Nat} (A : Mat R d) (k : Nat) :
    charPoly (kronId A k) = CRing.pow (charPoly A) k := by
  unfold charPoly
  have hmat : charMat (kronId A k) = kronId (charMat A) k := by
    induction k with
    | zero => apply ext; intro i; exact False.elim (by have h := i.isLt; simp only [Nat.zero_mul] at h; exact Nat.not_lt_zero _ h)
    | succ k ih =>
      apply ext; intro i j
      simp only [charMat, kronId, blockDiag]
      have hkd : (k + 1) * d = k * d + d := Nat.succ_mul k d
      by_cases hi : i.val < k * d
      · by_cases hj : j.val < k * d
        · simp only [hi, hj, dite_true]
          have hsub := congrFun (congrFun ih ⟨i.val, hi⟩) ⟨j.val, hj⟩
          simp only [charMat] at hsub
          by_cases hij : i = j
          · subst hij
            simp only [ite_true] at hsub ⊢
            exact hsub
          · have hne : (⟨i.val, hi⟩ : Fin (k * d)) ≠ ⟨j.val, hj⟩ := by
              intro h; apply hij; apply Fin.ext; have hv := congrArg Fin.val h; exact hv
            simp only [hij, hne, ite_false] at hsub ⊢
            exact hsub
        · simp only [hi, hj, dite_true, dite_false]
          have hne : i ≠ j := fun h => by subst h; exact hj hi
          simp only [hne, ite_false, CRing.neg_zero]
          apply Poly.ext; intro n; by_cases hn : n = 0 <;> simp [Poly.const, CRing.zero, Poly.zero, hn]
      · by_cases hj : j.val < k * d
        · simp only [hi, hj, dite_false, dite_true]
          have hne : i ≠ j := fun h => by subst h; exact hi hj
          simp only [hne, ite_false, CRing.neg_zero]
          apply Poly.ext; intro n; by_cases hn : n = 0 <;> simp [Poly.const, CRing.zero, Poly.zero, hn]
        · simp only [hi, hj, dite_false]
          by_cases hij : i = j
          · subst hij
            have h1 : (⟨i.val - k * d, by omega⟩ : Fin d) = ⟨i.val - k * d, by omega⟩ := rfl
            simp only [ite_true]
          · have hne : (⟨i.val - k * d, by omega⟩ : Fin d) ≠ ⟨j.val - k * d, by omega⟩ := by
              intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
            simp only [hij, hne, ite_false]
  rw [hmat, det_kronId]

def natFinSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => natFinSum (fun i : Fin k => f i.castSucc) + f (Fin.last k)

theorem natFinSum_split_first {k : Nat} (f : Fin (k + 1) → Nat) :
    natFinSum f = f ⟨0, Nat.zero_lt_succ k⟩ + natFinSum (fun i : Fin k => f i.succ) := by
  induction k with
  | zero => simp [natFinSum]
  | succ k ih =>
    change natFinSum (fun i : Fin (k + 1) => f i.castSucc) + f (Fin.last (k + 1)) = _
    rw [ih (fun i : Fin (k + 1) => f i.castSucc), Nat.add_assoc]; rfl

theorem degLe_add {p q : Poly R} {d : Nat} (hp : Poly.DegLe p d) (hq : Poly.DegLe q d) :
    Poly.DegLe (CRing.add p q) d := by
  intro n hn
  show CRing.add (p.coeff n) (q.coeff n) = CRing.zero
  rw [hp n hn, hq n hn, CRing.add_zero]

theorem degLe_finSum {k d : Nat} {f : Fin k → Poly R} (hf : ∀ i, Poly.DegLe (f i) d) :
    Poly.DegLe (CRing.finSum f) d := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    simp only [CRing.finSum]
    exact degLe_add (ih fun i => hf i.castSucc) (hf (Fin.last k))

theorem degLe_det_of_row_bounds {k : Nat} (M : Mat (Poly R) k) (d : Fin k → Nat)
    (hM : ∀ i j, Poly.DegLe (M i j) (d i)) :
    Poly.DegLe (det M) (natFinSum d) := by
  induction k with
  | zero =>
    intro n hn
    simp only [det, CRing.one, Poly.one]
    have : n ≠ 0 := by omega
    simp [this]
  | succ k ih =>
    rw [det, natFinSum_split_first d]
    apply degLe_finSum; intro j
    have hsign : Poly.DegLe (signPow (R := Poly R) j.val) 0 := by
      unfold signPow; split
      · intro n hn; simp only [CRing.one, Poly.one, Nat.ne_of_gt hn, ite_false]
      · intro n hn
        show CRing.neg ((Poly.one (R := R)).coeff n) = CRing.zero
        simp only [Poly.one, Nat.ne_of_gt hn, ite_false, CRing.neg_zero]
    have hmin : Poly.DegLe (det (minor M ⟨0, Nat.zero_lt_succ k⟩ j)) (natFinSum (fun i : Fin k => d i.succ)) := by
      apply ih (minor M ⟨0, Nat.zero_lt_succ k⟩ j) (fun i => d i.succ)
      intro i c
      simp only [minor, skipIdx]
      have h0 : ¬ (i.val < 0) := Nat.not_lt_zero _
      simp only [h0, ite_false]
      exact hM i.succ _
    have hprod := Poly.degLe_mul (hM ⟨0, Nat.zero_lt_succ k⟩ j) hmin
    have hfull := Poly.degLe_mul hsign hprod
    rw [Nat.zero_add] at hfull
    exact hfull

theorem natFinSum_const_one (k : Nat) : natFinSum (fun _ : Fin k => 1) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [natFinSum, ih]

theorem natFinSum_drop_one {k : Nat} (r : Fin k) :
    natFinSum (fun i : Fin k => if i = r then 0 else 1) + 1 = k := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ k ih =>
    simp only [natFinSum]
    by_cases hr : r = Fin.last k
    · subst hr
      simp only [ite_true, Nat.add_zero]
      have h1 : (fun i : Fin k => if i.castSucc = Fin.last k then 0 else 1) = (fun _ : Fin k => 1) := by
        funext i; have : i.castSucc ≠ Fin.last k := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        simp [this]
      rw [h1, natFinSum_const_one]
    · have hlt : r.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) (fun h => hr (Fin.ext h))
      let r' : Fin k := ⟨r.val, hlt⟩
      have hlast : Fin.last k ≠ r := Ne.symm hr
      simp only [hlast, ite_false]
      have h1 : (fun i : Fin k => if i.castSucc = r then 0 else 1) = (fun i : Fin k => if i = r' then 0 else 1) := by
        funext i
        by_cases hi : i = r'
        · subst hi; have : r'.castSucc = r := Fin.ext rfl; simp [this]
        · have : i.castSucc ≠ r := by
            intro h; apply hi; apply Fin.ext; have hv := congrArg Fin.val h; exact hv
          simp [hi, this]
      rw [h1]
      have hih := ih r'
      omega

/-- Degree bound and top two coefficients of `charPoly A`. -/
theorem charPoly_props {m : Nat} (A : Mat R m) :
    Poly.DegLe (charPoly A) m ∧
    (charPoly A).coeff m = CRing.one ∧
    (0 < m → (charPoly A).coeff (m - 1) = CRing.neg (trace A)) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, fun h => by omega⟩
    · intro n hn; simp only [charPoly, det, CRing.one, Poly.one, Nat.ne_of_gt hn, ite_false]
    · simp [charPoly, det, CRing.one, Poly.one]
  | succ m ih =>
    have hdeg_charMat : ∀ i j : Fin (m + 1), Poly.DegLe (charMat A i j) 1 := by
      intro i j n hn
      simp only [charMat]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        show CRing.add ((Poly.X (R := R)).coeff n) ((Poly.const (CRing.neg (A i i))).coeff n) = CRing.zero
        have h1 : n ≠ 1 := by omega
        have h0 : n ≠ 0 := by omega
        simp [Poly.X, Poly.const, h1, h0, CRing.add_zero]
      · simp only [hij, ite_false]
        have h0 : n ≠ 0 := by omega
        simp [Poly.const, h0]
    have hdeg_self : Poly.DegLe (charPoly A) (m + 1) := by
      have h1 := degLe_det_of_row_bounds (charMat A) (fun _ => 1) hdeg_charMat
      rw [natFinSum_const_one] at h1
      exact h1
    let term : Fin (m + 1) → Poly R := fun j =>
      CRing.mul (signPow (R := Poly R) j.val)
        (CRing.mul (charMat A ⟨0, Nat.zero_lt_succ m⟩ j)
          (det (minor (charMat A) ⟨0, Nat.zero_lt_succ m⟩ j)))
    have hterm_ne0 : ∀ j : Fin (m + 1), j ≠ ⟨0, Nat.zero_lt_succ m⟩ →
        (term j).coeff (m + 1) = CRing.zero ∧ (term j).coeff m = CRing.zero := by
      intro j hj
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      let r0 : Fin m := ⟨j.val - 1, by omega⟩
      have hdeg_min : Poly.DegLe (det (minor (charMat A) ⟨0, Nat.zero_lt_succ m⟩ j)) (natFinSum (fun i : Fin m => if i = r0 then 0 else 1)) := by
        apply degLe_det_of_row_bounds
        intro i c
        by_cases hir : i = r0
        · subst hir
          simp only [ite_true, minor, skipIdx]
          have h0 : ¬ (r0.val < 0) := Nat.not_lt_zero _
          simp only [h0, ite_false]
          have hne_idx : r0.succ ≠ skipIdx j c := by
            intro h
            have hval := congrArg Fin.val h
            simp only [Fin.val_succ, r0, skipIdx] at hval
            by_cases hc : c.val < j.val
            · simp only [hc, ite_true, Fin.val_castSucc] at hval; omega
            · simp only [hc, ite_false, Fin.val_succ] at hval; omega
          have hne_idx' : r0.succ ≠ (if c.val < j.val then c.castSucc else c.succ) := hne_idx
          simp only [charMat, hne_idx', ite_false]
          intro n hn; simp only [Poly.const, Nat.ne_of_gt hn, ite_false]
        · simp only [hir, ite_false, minor]
          exact hdeg_charMat _ _
      have hdeg_a0j : Poly.DegLe (charMat A ⟨0, Nat.zero_lt_succ m⟩ j) 0 := by
        have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ j := Ne.symm hj
        simp only [charMat, h0ne, ite_false]
        intro n hn; simp only [Poly.const, Nat.ne_of_gt hn, ite_false]
      have hdeg_sign : Poly.DegLe (signPow (R := Poly R) j.val) 0 := by
        unfold signPow; split
        · intro n hn; simp only [CRing.one, Poly.one, Nat.ne_of_gt hn, ite_false]
        · intro n hn; show CRing.neg ((Poly.one (R := R)).coeff n) = CRing.zero
          simp only [Poly.one, Nat.ne_of_gt hn, ite_false, CRing.neg_zero]
      have hdeg_term := Poly.degLe_mul hdeg_sign (Poly.degLe_mul hdeg_a0j hdeg_min)
      have hsum_d := natFinSum_drop_one r0
      constructor
      · exact hdeg_term (m + 1) (by omega)
      · exact hdeg_term m (by omega)
    have hcoeff_finSum : ∀ (k n : Nat) (f : Fin k → Poly R),
        (CRing.finSum f).coeff n = CRing.finSum (fun i => (f i).coeff n) := by
      intro k n f
      induction k with
      | zero => rfl
      | succ k ihk =>
        show CRing.add ((CRing.finSum (fun i : Fin k => f i.castSucc)).coeff n) ((f (Fin.last k)).coeff n) = _
        rw [ihk (fun i => f i.castSucc)]; rfl
    have hminor0 : minor (charMat A) ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ =
                   charMat (minor A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩) := by
      apply ext; intro a b
      simp only [minor, charMat, skipIdx]
      have ha : ¬ (a.val < 0) := Nat.not_lt_zero _
      have hb : ¬ (b.val < 0) := Nat.not_lt_zero _
      simp only [ha, hb, ite_false]
      by_cases hab : a = b
      · subst hab; simp
      · have : a.succ ≠ b.succ := fun h => hab (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
        simp [hab, this]
    have hterm0 : term ⟨0, Nat.zero_lt_succ m⟩ =
                  Poly.mul (Poly.add Poly.X (Poly.const (CRing.neg (A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩))))
                           (charPoly (minor A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)) := by
      have h0eq : term ⟨0, Nat.zero_lt_succ m⟩ =
          CRing.mul (signPow (R := Poly R) 0)
            (CRing.mul (charMat A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)
              (det (minor (charMat A) ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩))) := rfl
      rw [h0eq, hminor0]
      have hs0 : signPow (R := Poly R) 0 = CRing.one := rfl
      rw [hs0, CRing.one_mul]
      simp only [charMat, ite_true]; rfl
    have hmul_X_add : ∀ (c : R) (q : Poly R) (n : Nat),
        (Poly.mul (Poly.add Poly.X (Poly.const c)) q).coeff (n + 1) =
        CRing.add (q.coeff n) (CRing.mul c (q.coeff (n + 1))) := by
      intro c q n
      have hdist : Poly.mul (Poly.add Poly.X (Poly.const c)) q =
                   Poly.add (Poly.mul Poly.X q) (Poly.mul (Poly.const c) q) := by
        rw [Poly.mul_comm, Poly.left_distrib, Poly.mul_comm q Poly.X, Poly.mul_comm q (Poly.const c)]
      rw [hdist]
      show CRing.add ((Poly.mul Poly.X q).coeff (n + 1)) ((Poly.mul (Poly.const c) q).coeff (n + 1)) = _
      congr 1
      · simp only [Poly.mul, Poly.X]
        have hf : (fun i : Fin (n + 1 + 1) => CRing.mul (if i.val = 1 then CRing.one else CRing.zero) (q.coeff (n + 1 - i.val)))
                = (fun i : Fin (n + 1 + 1) => if i = ⟨1, by omega⟩ then q.coeff n else CRing.zero) := by
          funext i
          by_cases hi : i.val = 1
          · have hfin : i = ⟨1, by omega⟩ := Fin.ext hi
            have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
            rw [hfin]; simp only [ite_true, hsub, CRing.one_mul]
          · have hne : i ≠ ⟨1, by omega⟩ := fun h => hi (congrArg Fin.val h)
            simp only [hi, hne, ite_false, CRing.zero_mul]
        rw [hf, CRing.finSum_single]
      · simp only [Poly.mul, Poly.const]
        have hf : (fun i : Fin (n + 1 + 1) => CRing.mul (if i.val = 0 then c else CRing.zero) (q.coeff (n + 1 - i.val)))
                = (fun i : Fin (n + 1 + 1) => if i = ⟨0, Nat.zero_lt_succ _⟩ then CRing.mul c (q.coeff (n + 1)) else CRing.zero) := by
          funext i
          by_cases hi : i.val = 0
          · have hfin : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
            have hsub : n + 1 - 0 = n + 1 := Nat.sub_zero (n + 1)
            rw [hfin]; simp only [ite_true, hsub]
          · have hne : i ≠ ⟨0, Nat.zero_lt_succ _⟩ := fun h => hi (congrArg Fin.val h)
            simp only [hi, hne, ite_false, CRing.zero_mul]
        rw [hf, CRing.finSum_single]
    obtain ⟨ih_deg, ih_top, ih_sub⟩ := ih (minor A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)
    refine ⟨hdeg_self, ?_, ?_⟩
    · show (CRing.finSum term).coeff (m + 1) = CRing.one
      rw [hcoeff_finSum]
      have hsingle : (fun j : Fin (m + 1) => (term j).coeff (m + 1))
                   = (fun j : Fin (m + 1) => if j = ⟨0, Nat.zero_lt_succ m⟩ then (term ⟨0, Nat.zero_lt_succ m⟩).coeff (m + 1) else CRing.zero) := by
        funext j
        by_cases hj : j = ⟨0, Nat.zero_lt_succ m⟩
        · rw [hj]; simp only [ite_true]
        · simp only [hj, ite_false]; exact (hterm_ne0 j hj).1
      rw [hsingle, CRing.finSum_single, hterm0, hmul_X_add, ih_top, ih_deg (m + 1) (Nat.lt_succ_self m),
          CRing.mul_zero, CRing.add_zero]
    · intro _
      show (CRing.finSum term).coeff m = CRing.neg (trace A)
      rw [hcoeff_finSum]
      have hsingle : (fun j : Fin (m + 1) => (term j).coeff m)
                   = (fun j : Fin (m + 1) => if j = ⟨0, Nat.zero_lt_succ m⟩ then (term ⟨0, Nat.zero_lt_succ m⟩).coeff m else CRing.zero) := by
        funext j
        by_cases hj : j = ⟨0, Nat.zero_lt_succ m⟩
        · rw [hj]; simp only [ite_true]
        · simp only [hj, ite_false]; exact (hterm_ne0 j hj).2
      rw [hsingle, CRing.finSum_single, hterm0]
      have htrace_split : trace A = CRing.add (A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)
                                              (trace (minor A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)) := by
        have hsplit : ∀ (k : Nat) (f : Fin (k + 1) → R),
            CRing.finSum f = CRing.add (f ⟨0, Nat.zero_lt_succ k⟩) (CRing.finSum (fun i : Fin k => f i.succ)) := by
          intro k f
          induction k with
          | zero => simp [CRing.finSum, CRing.zero_add, CRing.add_zero]
          | succ k ihk =>
            change CRing.add (CRing.finSum (fun i : Fin (k + 1) => f i.castSucc)) (f (Fin.last (k + 1))) = _
            rw [ihk (fun i : Fin (k + 1) => f i.castSucc), CRing.add_assoc]; rfl
        unfold trace
        rw [hsplit m (fun i => A i i)]
        congr 1
      rw [htrace_split, CRing.neg_add]
      cases m with
      | zero =>
        have h1 : charPoly (minor A ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩) = Poly.one := rfl
        rw [h1]
        have hmul1 : Poly.mul (Poly.add Poly.X (Poly.const (CRing.neg (A ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)))) Poly.one
                   = Poly.add Poly.X (Poly.const (CRing.neg (A ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩))) := by
          rw [Poly.mul_comm, Poly.one_mul]
        rw [hmul1]
        show CRing.add ((Poly.X (R := R)).coeff 0) ((Poly.const (CRing.neg (A ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩))).coeff 0)
           = CRing.add (CRing.neg (A ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)) (CRing.neg CRing.zero)
        simp [Poly.X, Poly.const, CRing.zero_add, CRing.neg_zero, CRing.add_zero]
      | succ m' =>
        rw [hmul_X_add, ih_top, CRing.mul_one]
        have hsub_ih : (charPoly (minor A ⟨0, Nat.zero_lt_succ (m' + 1)⟩ ⟨0, Nat.zero_lt_succ (m' + 1)⟩)).coeff m'
                     = CRing.neg (trace (minor A ⟨0, Nat.zero_lt_succ (m' + 1)⟩ ⟨0, Nat.zero_lt_succ (m' + 1)⟩)) :=
          ih_sub (Nat.succ_pos m')
        rw [hsub_ih, CRing.add_comm]

theorem charPoly_int {K : Type u} [Field0 K] {m : Nat} (A : Mat K m)
    (hA : ∀ i j, IsInt (A i j)) : ∀ n, IsInt ((charPoly A).coeff n) := by
  have isInt_add : ∀ {x y : K}, IsInt x → IsInt y → IsInt (CRing.add x y) := by
    intro x y ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, by rw [ha, hb, CRing.intCast_add]⟩
  have isInt_neg : ∀ {x : K}, IsInt x → IsInt (CRing.neg x) := by
    intro x ⟨a, ha⟩; exact ⟨-a, by rw [ha, CRing.intCast_neg]⟩
  have isInt_mul : ∀ {x y : K}, IsInt x → IsInt y → IsInt (CRing.mul x y) := by
    intro x y ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a * b, by rw [ha, hb, CRing.intCast_mul]⟩
  have isInt_finSum : ∀ {k : Nat} {f : Fin k → K}, (∀ i, IsInt (f i)) → IsInt (CRing.finSum f) := by
    intro k f hf; induction k with
    | zero => exact isInt_zero
    | succ k ihk => exact isInt_add (ihk fun i => hf i.castSucc) (hf (Fin.last k))
  have isInt_poly_mul : ∀ {p q : Poly K}, (∀ n, IsInt (p.coeff n)) → (∀ n, IsInt (q.coeff n)) →
      ∀ n, IsInt ((Poly.mul p q).coeff n) := by
    intro p q hp hq n; exact isInt_finSum fun i => isInt_mul (hp i.val) (hq (n - i.val))
  have isInt_det : ∀ {k : Nat} (M : Mat (Poly K) k), (∀ i j n, IsInt ((M i j).coeff n)) →
      ∀ n, IsInt ((det M).coeff n) := by
    intro k; induction k with
    | zero =>
      intro _ _ n; simp only [det, CRing.one, Poly.one]
      split; exact isInt_one; exact isInt_zero
    | succ k ihk =>
      intro M hM n
      have hcoeff_finSum : ∀ (t : Nat) (f : Fin t → Poly K),
          (CRing.finSum f).coeff n = CRing.finSum (fun i => (f i).coeff n) := by
        intro t f; induction t with
        | zero => rfl
        | succ t iht =>
          show CRing.add ((CRing.finSum (fun i : Fin t => f i.castSucc)).coeff n) ((f (Fin.last t)).coeff n) = _
          rw [iht (fun i => f i.castSucc)]; rfl
      rw [det, hcoeff_finSum]
      apply isInt_finSum; intro j
      apply isInt_poly_mul
      · intro r; unfold signPow; split
        · simp only [CRing.one, Poly.one]; split; exact isInt_one; exact isInt_zero
        · show IsInt (CRing.neg ((Poly.one (R := K)).coeff r))
          apply isInt_neg; simp only [Poly.one]; split; exact isInt_one; exact isInt_zero
      · apply isInt_poly_mul (hM ⟨0, Nat.zero_lt_succ k⟩ j)
        exact ihk (minor M ⟨0, Nat.zero_lt_succ k⟩ j) (fun a b r => hM _ _ r)
  apply isInt_det (charMat A)
  intro i j n
  simp only [charMat]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    show IsInt (CRing.add ((Poly.X (R := K)).coeff n) ((Poly.const (CRing.neg (A i i))).coeff n))
    apply isInt_add
    · simp only [Poly.X]; split; exact isInt_one; exact isInt_zero
    · simp only [Poly.const]; split; exact isInt_neg (hA i i); exact isInt_zero
  · simp only [hij, ite_false, Poly.const]
    split; exact isInt_neg (hA i j); exact isInt_zero

theorem trace_kronId {d : Nat} (A : Mat R d) (k : Nat) :
    trace (kronId A k) = CRing.mul (CRing.natCast k) (trace A) := by
  have htrace_blockDiag : ∀ {a b : Nat} (X : Mat R a) (Y : Mat R b),
      trace (blockDiag X Y) = CRing.add (trace X) (trace Y) := by
    intro a b X Y
    unfold trace
    rw [CRing.finSum_add_split]
    congr 1
    · apply CRing.finSum_congr; intro i
      simp only [blockDiag, i.isLt, dite_true]
    · apply CRing.finSum_congr; intro j
      have hnot : ¬ (a + j.val < a) := by omega
      simp only [blockDiag, hnot, dite_false]
      have hsub : a + j.val - a = j.val := by omega
      congr 1 <;> (apply Fin.ext; exact hsub)
  have htrace_cast : ∀ {m1 m2 : Nat} (h : m1 = m2) (X : Mat R m1) (Y : Mat R m2),
      (∀ i, X i i = Y ⟨i.val, h ▸ i.isLt⟩ ⟨i.val, h ▸ i.isLt⟩) → trace X = trace Y := by
    intro m1 m2 h X Y hXY; subst h; unfold trace; exact CRing.finSum_congr hXY
  induction k with
  | zero =>
    have h0 : trace (kronId A 0) = trace (id (R := R) 0) :=
      htrace_cast (Nat.zero_mul d) (kronId A 0) (id 0)
        (fun i => False.elim (by have h := i.isLt; simp only [Nat.zero_mul] at h; exact Nat.not_lt_zero _ h))
    rw [h0]; simp [trace, CRing.finSum, CRing.natCast, CRing.zero_mul]
  | succ k ih =>
    have h1 : trace (kronId A (k + 1)) = trace (blockDiag (kronId A k) A) :=
      htrace_cast (Nat.succ_mul k d) (kronId A (k + 1)) (blockDiag (kronId A k) A) (fun _ => rfl)
    rw [h1, htrace_blockDiag, ih, CRing.natCast, CRing.right_distrib, CRing.one_mul]

/-- Key algebraic obstruction: an integer matrix of trace `-1` CANNOT be similar over a
    char-0 field `K` to `kronId A k` with `k ≥ 2` and `r ≥ 1`! -/
theorem no_int_similar_kronId_neg_one {K : Type u} [Field0 K] {r k : Nat}
    (hr : 0 < r) (hk : 2 ≤ k)
    (M P Q : Mat K (k * r)) (A : Mat K r)
    (hM_int : ∀ i j, IsInt (M i j))
    (hM_tr : trace M = CRing.neg CRing.one)
    (hPQ : mul P Q = id (k * r))
    (hsim : mul P (mul M Q) = kronId A k) : False := by
  have hchar : CRing.pow (charPoly A) k = charPoly M := by
    rw [← charPoly_kronId A k, ← hsim, charPoly_similar M P Q hPQ]
  obtain ⟨hdegA, htopA, hsubA⟩ := charPoly_props A
  have hA_int := poly_pow_int_imp_int (charPoly A) r k (by omega) hdegA htopA
    (fun n => by rw [hchar]; exact charPoly_int M hM_int n)
  have htr_neg_int : IsInt (CRing.neg (trace A)) := by
    rw [← hsubA hr]; exact hA_int (r - 1)
  obtain ⟨t_neg, ht_neg⟩ := htr_neg_int
  have htrA : trace A = CRing.intCast (-t_neg) := by
    rw [CRing.intCast_neg, ← ht_neg, CRing.neg_neg]
  have htr_sim : trace (kronId A k) = trace M := by
    have hkr_pos : 0 < k * r := Nat.mul_pos (by omega) hr
    have hcp_eq : charPoly (kronId A k) = charPoly M := by
      rw [← hsim, charPoly_similar M P Q hPQ]
    have h1 := (charPoly_props (kronId A k)).2.2 hkr_pos
    have h2 := (charPoly_props M).2.2 hkr_pos
    rw [hcp_eq] at h1
    have hneg : CRing.neg (trace (kronId A k)) = CRing.neg (trace M) := h1.symm.trans h2
    have := congrArg CRing.neg hneg
    rw [CRing.neg_neg, CRing.neg_neg] at this
    exact this
  rw [trace_kronId, htrA, hM_tr] at htr_sim
  have hcast_eq : CRing.intCast (R := K) ((k : Int) * (-t_neg)) = CRing.intCast (-1 : Int) := by
    rw [CRing.intCast_mul]
    have h1 : CRing.intCast (R := K) (-1 : Int) = CRing.neg CRing.one := by
      change CRing.neg (CRing.natCast 1) = CRing.neg CRing.one
      simp [CRing.natCast, CRing.zero_add]
    rw [h1]
    exact htr_sim
  have hint_eq : (k : Int) * (-t_neg) = -1 := Field0.intCast_injective hcast_eq
  have habs := congrArg Int.natAbs hint_eq
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_one] at habs
  cases ht0 : t_neg.natAbs with
  | zero => rw [ht0, Nat.mul_zero] at habs; omega
  | succ t' =>
    rw [ht0] at habs
    have hge : k * 1 ≤ k * (t' + 1) := Nat.mul_le_mul_left k (Nat.succ_pos t')
    omega

end Mat

end Matrices

/-! ## Section 4: Vector Spaces over `Field0` and Idempotent Splitting -/

section VectorSpace

variable {K : Type u} [Field0 K]

abbrev Vec (K : Type u) (d : Nat) := Fin d → K

def vecZero (d : Nat) : Vec K d := fun _ => CRing.zero
def vecAdd {d : Nat} (u v : Vec K d) : Vec K d := fun i => CRing.add (u i) (v i)
def vecScale {d : Nat} (c : K) (u : Vec K d) : Vec K d := fun i => CRing.mul c (u i)
def vecLinComb {r d : Nat} (c : Fin r → K) (B : Fin r → Vec K d) : Vec K d :=
  fun j => CRing.finSum (fun i => CRing.mul (c i) (B i j))
def vecMatMul {d : Nat} (v : Vec K d) (M : Mat K d) : Vec K d :=
  fun j => CRing.finSum (fun i => CRing.mul (v i) (M i j))

def LinIndep {r d : Nat} (B : Fin r → Vec K d) : Prop :=
  ∀ c : Fin r → K, (∀ j, vecLinComb c B j = CRing.zero) → ∀ i, c i = CRing.zero

def InSpan {r d : Nat} (B : Fin r → Vec K d) (v : Vec K d) : Prop :=
  ∃ c : Fin r → K, ∀ j, v j = vecLinComb c B j

/-- Any linearly independent family in `K^d` has size `r ≤ d`. -/
theorem linIndep_le_dim : ∀ {d r : Nat} (B : Fin r → Vec K d), LinIndep B → r ≤ d := by
  intro d
  induction d with
  | zero =>
    intro r B hB
    cases r with
    | zero => exact Nat.le_refl 0
    | succ r' =>
      exfalso
      have h0 := hB (fun _ => CRing.one) (fun j => Fin.elim0 j) ⟨0, Nat.zero_lt_succ r'⟩
      exact Field0.one_ne_zero h0
  | succ d ih =>
    intro r B hB
    by_cases hall0 : ∀ i : Fin r, B i (Fin.last d) = CRing.zero
    · -- All last coordinates vanish: restrict to Fin d!
      have hB' : LinIndep (fun (i : Fin r) (j : Fin d) => B i j.castSucc) := by
        intro c hc
        apply hB c; intro j
        by_cases hj : j = Fin.last d
        · subst hj
          unfold vecLinComb
          rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun i => by rw [hall0 i, CRing.mul_zero])]
          exact CRing.finSum_zero
        · have hlt : j.val < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))
          have hcast : (⟨j.val, hlt⟩ : Fin d).castSucc = j := Fin.ext rfl
          rw [← hcast]; exact hc ⟨j.val, hlt⟩
      exact Nat.le_succ_of_le (ih _ hB')
    · -- Some vector B i0 has nonzero last coordinate: eliminate it from the other r - 1 vectors!
      have hex : ∃ i0 : Fin r, B i0 (Fin.last d) ≠ CRing.zero := by
        apply Classical.byContradiction; intro hno
        apply hall0; intro i; apply Classical.byContradiction; intro hne; exact hno ⟨i, hne⟩
      obtain ⟨i0, hi0⟩ := hex
      cases r with
      | zero => exact Nat.zero_le _
      | succ r' =>
        let inv0 := Field0.inv (B i0 (Fin.last d))
        let B' : Fin r' → Vec K d := fun i j =>
          let idx := Mat.skipIdx i0 i
          CRing.sub (B idx j.castSucc)
            (CRing.mul (CRing.mul (B idx (Fin.last d)) inv0) (B i0 j.castSucc))
        have hB' : LinIndep B' := by
          intro c hc
          -- Construct full coefficient vector cFull on Fin (r' + 1)
          let cFull : Fin (r' + 1) → K := fun idx =>
            if h : idx = i0 then
              CRing.neg (CRing.finSum (fun i : Fin r' =>
                CRing.mul (c i) (CRing.mul (B (Mat.skipIdx i0 i) (Fin.last d)) inv0)))
            else
              c ⟨if idx.val < i0.val then idx.val else idx.val - 1, by
                have := Fin.val_ne_of_ne h; split <;> omega⟩
          -- Helper: ∑_{idx : Fin (r'+1)} f idx = f i0 + ∑_{i : Fin r'} f (skipIdx i0 i)
          have hsum_split : ∀ (f : Fin (r' + 1) → K),
              CRing.finSum f = CRing.add (f i0) (CRing.finSum (fun i : Fin r' => f (Mat.skipIdx i0 i))) := by
            intro f
            let g : Fin (r' + 1) → K := fun idx => if idx = i0 then CRing.zero else f idx
            have hfg : ∀ idx, f idx = CRing.add (if idx = i0 then f i0 else CRing.zero) (g idx) := by
              intro idx; by_cases h : idx = i0
              · subst h; simp [g, CRing.add_zero]
              · simp [g, h, CRing.zero_add]
            rw [CRing.finSum_congr hfg, CRing.finSum_add, CRing.finSum_single]
            congr 1
            -- Show ∑ g = ∑_{i : Fin r'} g (skipIdx i0 i) = ∑_{i : Fin r'} f (skipIdx i0 i)
            have hskip : ∀ (n : Nat) (p : Fin (n + 1)) (h : Fin (n + 1) → K), h p = CRing.zero →
                CRing.finSum h = CRing.finSum (fun i : Fin n => h (Mat.skipIdx p i)) := by
              intro n; induction n with
              | zero =>
                intro p h hp; have : p = Fin.last 0 := Fin.ext (by omega)
                subst this; change CRing.add CRing.zero (h (Fin.last 0)) = CRing.zero
                rw [hp, CRing.add_zero]
              | succ n ihn =>
                intro p h hp
                by_cases hpl : p = Fin.last (n + 1)
                · subst hpl
                  change CRing.add (CRing.finSum (fun i : Fin (n + 1) => h i.castSucc)) (h (Fin.last (n + 1))) = _
                  rw [hp, CRing.add_zero]
                  apply CRing.finSum_congr; intro i; unfold Mat.skipIdx; simp [i.isLt]
                · have hplt : p.val < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) (fun h => hpl (Fin.ext h))
                  let p' : Fin (n + 1) := ⟨p.val, hplt⟩
                  have hp'_eq : p'.castSucc = p := Fin.ext rfl
                  change CRing.add (CRing.finSum (fun i : Fin (n + 1) => h i.castSucc)) (h (Fin.last (n + 1))) =
                         CRing.add (CRing.finSum (fun i : Fin n => h (Mat.skipIdx p i.castSucc))) (h (Mat.skipIdx p (Fin.last n)))
                  have hlast : Mat.skipIdx p (Fin.last n) = Fin.last (n + 1) := by
                    unfold Mat.skipIdx; have : ¬ (n < p.val) := by omega
                    simp only [Fin.val_last, this, ite_false]; exact Fin.ext rfl
                  rw [hlast]; congr 1
                  rw [ihn p' (fun i => h i.castSucc) (by rw [hp'_eq]; exact hp)]
                  apply CRing.finSum_congr; intro i; congr 1
                  unfold Mat.skipIdx
                  by_cases hi : i.val < p.val
                  · simp [hi, p']
                  · simp only [Fin.val_castSucc, hi, ite_false, p']; exact Fin.ext rfl
            rw [hskip r' i0 g (by simp [g])]
            apply CRing.finSum_congr; intro i
            have hne : Mat.skipIdx i0 i ≠ i0 := by
              intro h; unfold Mat.skipIdx at h
              by_cases hi : i.val < i0.val
              · simp only [hi, ite_true] at h; have := congrArg Fin.val h; simp at this; omega
              · simp only [hi, ite_false] at h; have := congrArg Fin.val h; simp at this; omega
            simp [g, hne]
          have hcFull_skip : ∀ i : Fin r', cFull (Mat.skipIdx i0 i) = c i := by
            intro i
            have hne : Mat.skipIdx i0 i ≠ i0 := by
              intro h; unfold Mat.skipIdx at h
              by_cases hi : i.val < i0.val
              · simp only [hi, ite_true] at h; have := congrArg Fin.val h; simp at this; omega
              · simp only [hi, ite_false] at h; have := congrArg Fin.val h; simp at this; omega
            dsimp [cFull]; rw [dif_neg hne]
            congr 1; apply Fin.ext; unfold Mat.skipIdx
            by_cases hi : i.val < i0.val
            · simp [hi]
            · have hnot : ¬ (i.val + 1 < i0.val) := by omega
              simp only [hi, ite_false, Fin.val_succ, hnot]; omega
          have hcFull_zero : ∀ j : Fin (d + 1), vecLinComb cFull B j = CRing.zero := by
            intro j; unfold vecLinComb
            rw [hsum_split]
            have hci0 : cFull i0 = CRing.neg (CRing.finSum (fun i : Fin r' =>
                CRing.mul (c i) (CRing.mul (B (Mat.skipIdx i0 i) (Fin.last d)) inv0))) := by
              dsimp [cFull]; rw [dif_pos rfl]
            rw [hci0, CRing.finSum_congr (fun i => congrArg (fun x => CRing.mul x _) (hcFull_skip i))]
            by_cases hj : j = Fin.last d
            · subst hj
              rw [CRing.neg_mul, CRing.finSum_mul_right]
              have hsimp : (fun i : Fin r' => CRing.mul (CRing.mul (c i) (CRing.mul (B (Mat.skipIdx i0 i) (Fin.last d)) inv0)) (B i0 (Fin.last d)))
                         = (fun i : Fin r' => CRing.mul (c i) (B (Mat.skipIdx i0 i) (Fin.last d))) := by
                funext i
                rw [CRing.mul_assoc (c i), CRing.mul_assoc (B (Mat.skipIdx i0 i) (Fin.last d)),
                    CRing.mul_comm inv0 (B i0 (Fin.last d)), Field0.mul_inv_cancel _ hi0, CRing.mul_one]
              rw [hsimp, CRing.add_left_neg]
            · have hlt : j.val < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))
              have hcast : (⟨j.val, hlt⟩ : Fin d).castSucc = j := Fin.ext rfl
              rw [← hcast]
              have hcj := hc ⟨j.val, hlt⟩
              unfold vecLinComb B' at hcj
              have hsub_sum : CRing.finSum (fun i : Fin r' => CRing.mul (c i) (CRing.sub (B (Mat.skipIdx i0 i) (⟨j.val, hlt⟩ : Fin d).castSucc)
                  (CRing.mul (CRing.mul (B (Mat.skipIdx i0 i) (Fin.last d)) inv0) (B i0 (⟨j.val, hlt⟩ : Fin d).castSucc))))
                = CRing.add (CRing.neg (CRing.mul (CRing.finSum (fun i : Fin r' =>
                    CRing.mul (c i) (CRing.mul (B (Mat.skipIdx i0 i) (Fin.last d)) inv0))) (B i0 (⟨j.val, hlt⟩ : Fin d).castSucc)))
                  (CRing.finSum (fun i : Fin r' => CRing.mul (c i) (B (Mat.skipIdx i0 i) (⟨j.val, hlt⟩ : Fin d).castSucc))) := by
                rw [CRing.finSum_mul_right, CRing.add_comm]
                have hneg_sum : ∀ (t : Nat) (f : Fin t → K),
                    CRing.neg (CRing.finSum f) = CRing.finSum (fun i => CRing.neg (f i)) := by
                  intro t f; induction t with
                  | zero => exact CRing.neg_zero
                  | succ t iht => simp only [CRing.finSum]; rw [CRing.neg_add, iht (fun i => f i.castSucc)]
                rw [hneg_sum, ← CRing.finSum_add]
                apply CRing.finSum_congr; intro i
                unfold CRing.sub
                rw [CRing.left_distrib, CRing.mul_neg, CRing.mul_assoc (c i)]
              rw [CRing.neg_mul, ← hsub_sum]
              exact hcj
          intro i
          rw [← hcFull_skip i]
          exact hB cFull hcFull_zero (Mat.skipIdx i0 i)
        exact Nat.succ_le_succ (ih B' hB')

/-- Extract a finite basis of any subspace `S` of `K^d`. -/
theorem basis_of_subspace {d : Nat} (S : Vec K d → Prop)
    (h0 : S (vecZero d))
    (hadd : ∀ u v, S u → S v → S (vecAdd u v))
    (hscale : ∀ c u, S u → S (vecScale c u)) :
    ∃ (r : Nat) (B : Fin r → Vec K d), r ≤ d ∧ LinIndep B ∧ (∀ i, S (B i)) ∧ (∀ v, S v → InSpan B v) := by
  -- Strong induction on `d - r`: given any linearly independent B of size r in S, extend it to a basis!
  suffices hext : ∀ (gap : Nat) (r : Nat) (B : Fin r → Vec K d),
      d - r = gap → r ≤ d → LinIndep B → (∀ i, S (B i)) →
      ∃ (r' : Nat) (B' : Fin r' → Vec K d), r' ≤ d ∧ LinIndep B' ∧ (∀ i, S (B' i)) ∧ (∀ v, S v → InSpan B' v) by
    exact hext d 0 (fun i => Fin.elim0 i) (Nat.sub_zero d) (Nat.zero_le d) (fun _ _ i => Fin.elim0 i) (fun i => Fin.elim0 i)
  intro gap
  refine Nat.strongRecOn (motive := fun gap => ∀ (r : Nat) (B : Fin r → Vec K d),
      d - r = gap → r ≤ d → LinIndep B → (∀ i, S (B i)) →
      ∃ (r' : Nat) (B' : Fin r' → Vec K d), r' ≤ d ∧ LinIndep B' ∧ (∀ i, S (B' i)) ∧ (∀ v, S v → InSpan B' v)) gap ?_
  intro gap ih r B hgap hrle hB_ind hB_in
  by_cases hspan : ∀ v, S v → InSpan B v
  · exact ⟨r, B, hrle, hB_ind, hB_in, hspan⟩
  · have hex : ∃ v, S v ∧ ¬ InSpan B v := by
      apply Classical.byContradiction; intro hno
      apply hspan; intro v hv; apply Classical.byContradiction; intro hns; exact hno ⟨v, hv, hns⟩
    obtain ⟨v, hvS, hv_not⟩ := hex
    let B1 : Fin (r + 1) → Vec K d := fun i =>
      if h : i.val < r then B ⟨i.val, h⟩ else v
    have hB1_ind : LinIndep B1 := by
      intro c hc
      have hlast0 : c (Fin.last r) = CRing.zero := by
        apply Classical.byContradiction; intro hne
        apply hv_not
        let invc := Field0.inv (c (Fin.last r))
        refine ⟨fun i => CRing.neg (CRing.mul invc (c i.castSucc)), ?_⟩
        intro j
        have hcj := hc j
        unfold vecLinComb at hcj ⊢
        simp only [CRing.finSum] at hcj
        have hB1_last : B1 (Fin.last r) j = v j := by dsimp [B1]; simp
        have hB1_cast : ∀ i : Fin r, B1 i.castSucc j = B i j := by
          intro i; dsimp [B1]; simp [i.isLt]
        rw [hB1_last, CRing.finSum_congr (fun i => congrArg (CRing.mul _) (hB1_cast i))] at hcj
        have hmul := congrArg (CRing.mul invc) hcj
        rw [CRing.mul_zero, CRing.left_distrib, ← CRing.mul_assoc invc,
            CRing.mul_comm invc (c (Fin.last r)), Field0.mul_inv_cancel _ hne, CRing.one_mul] at hmul
        have hv_eq := CRing.neg_eq_of_add_eq_zero hmul
        rw [← hv_eq, CRing.finSum_mul_left]
        have hneg_sum : ∀ (t : Nat) (f : Fin t → K),
            CRing.neg (CRing.finSum f) = CRing.finSum (fun i => CRing.neg (f i)) := by
          intro t f; induction t with
          | zero => exact CRing.neg_zero
          | succ t iht => simp only [CRing.finSum]; rw [CRing.neg_add, iht (fun i => f i.castSucc)]
        rw [hneg_sum]
        apply CRing.finSum_congr; intro i
        rw [CRing.neg_mul, CRing.mul_assoc]
      intro i
      by_cases hi : i = Fin.last r
      · subst hi; exact hlast0
      · have hlt : i.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
        have hcast : (⟨i.val, hlt⟩ : Fin r).castSucc = i := Fin.ext rfl
        rw [← hcast]
        apply hB_ind (fun k => c k.castSucc)
        intro j
        have hcj := hc j
        unfold vecLinComb at hcj ⊢
        simp only [CRing.finSum] at hcj
        rw [hlast0, CRing.zero_mul, CRing.add_zero] at hcj
        rw [← hcj]
        apply CRing.finSum_congr; intro k
        dsimp [B1]; simp [k.isLt]
    have hr1_le : r + 1 ≤ d := linIndep_le_dim B1 hB1_ind
    have hB1_in : ∀ i, S (B1 i) := by
      intro i; dsimp [B1]; split
      · exact hB_in _
      · exact hvS
    exact ih (d - (r + 1)) (by omega) (r + 1) B1 rfl hr1_le hB1_ind hB1_in

/-- Diagonal idempotent matrix `diag(I_r, 0)` of size `d`. -/
def diagId (d r : Nat) : Mat K d :=
  fun i j => if i = j ∧ i.val < r then CRing.one else CRing.zero

/-- Idempotent splitting: every nonzero idempotent `E ∈ M_d(K)` is similar to `diag(I_r, 0)`
    with `1 ≤ r ≤ d`. -/
theorem idempotent_split {d : Nat} (E : Mat K d)
    (hidem : Mat.mul E E = E) (hne0 : E ≠ Mat.zero d) :
    ∃ (r : Nat) (P Q : Mat K d), 0 < r ∧ r ≤ d ∧
      Mat.mul P Q = Mat.id d ∧ Mat.mul Q P = Mat.id d ∧
      Mat.mul P (Mat.mul E Q) = diagId d r := by
  -- Subspaces im(E) = {v | v*E = v} and ker(E) = {v | v*E = 0}
  let ImE : Vec K d → Prop := fun v => vecMatMul v E = v
  let KerE : Vec K d → Prop := fun v => vecMatMul v E = vecZero d
  have hvm_zero : vecMatMul (vecZero d) E = vecZero d := by
    funext j; unfold vecMatMul vecZero
    rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]
    exact CRing.finSum_zero
  have hvm_add : ∀ u v : Vec K d, vecMatMul (vecAdd u v) E = vecAdd (vecMatMul u E) (vecMatMul v E) := by
    intro u v; funext j; unfold vecMatMul vecAdd
    rw [← CRing.finSum_add]; apply CRing.finSum_congr; intro i; exact CRing.right_distrib _ _ _
  have hvm_scale : ∀ (c : K) (u : Vec K d), vecMatMul (vecScale c u) E = vecScale c (vecMatMul u E) := by
    intro c u; funext j; unfold vecMatMul vecScale
    rw [CRing.finSum_mul_left]; apply CRing.finSum_congr; intro i; exact CRing.mul_assoc _ _ _
  have hvm_mul : ∀ (v : Vec K d) (A B : Mat K d), vecMatMul (vecMatMul v A) B = vecMatMul v (Mat.mul A B) := by
    intro v A B; funext j; unfold vecMatMul Mat.mul
    rw [CRing.finSum_congr (fun i => CRing.finSum_mul_right _ _), CRing.finSum_comm]
    apply CRing.finSum_congr; intro l; rw [CRing.finSum_mul_left]
    apply CRing.finSum_congr; intro i; exact CRing.mul_assoc _ _ _
  obtain ⟨r, B1, hr_le, hB1_ind, hB1_im, hB1_span⟩ := basis_of_subspace ImE
    hvm_zero
    (fun u v hu hv => by show vecMatMul (vecAdd u v) E = vecAdd u v; rw [hvm_add, hu, hv])
    (fun c u hu => by show vecMatMul (vecScale c u) E = vecScale c u; rw [hvm_scale, hu])
  obtain ⟨s, B2, hs_le, hB2_ind, hB2_ker, hB2_span⟩ := basis_of_subspace KerE
    hvm_zero
    (fun u v hu hv => by
      show vecMatMul (vecAdd u v) E = vecZero d
      rw [hvm_add, hu, hv]; funext j; exact CRing.add_zero _)
    (fun c u hu => by
      show vecMatMul (vecScale c u) E = vecZero d
      rw [hvm_scale, hu]; funext j; exact CRing.mul_zero _)
  -- Concatenate B1 and B2 into B : Fin (r + s) → Vec K d
  let B : Fin (r + s) → Vec K d := fun i =>
    if h : i.val < r then B1 ⟨i.val, h⟩ else B2 ⟨i.val - r, by omega⟩
  have hB_ind : LinIndep B := by
    intro c hc
    -- Split sum into u1 ∈ ImE and u2 ∈ KerE: u1 + u2 = 0 => (u1 + u2) E = u1 = 0, so u2 = 0!
    let c1 : Fin r → K := fun i => c ⟨i.val, by omega⟩
    let c2 : Fin s → K := fun j => c ⟨r + j.val, by omega⟩
    let u1 := vecLinComb c1 B1
    let u2 := vecLinComb c2 B2
    have hsplit_sum : ∀ j : Fin d, vecLinComb c B j = CRing.add (u1 j) (u2 j) := by
      intro j; unfold vecLinComb u1 u2
      rw [CRing.finSum_add_split]
      congr 1
      · apply CRing.finSum_congr; intro i; dsimp [B, c1]; simp [i.isLt]
      · apply CRing.finSum_congr; intro l; dsimp [B, c2]
        have hnot : ¬ (r + l.val < r) := by omega
        simp only [hnot, dite_false]
        have hsub : (⟨r + l.val - r, by omega⟩ : Fin s) = l := Fin.ext (by simp only; omega)
        rw [hsub]
    have hcomb_im : ∀ (t : Nat) (coeff : Fin t → K) (V : Fin t → Vec K d),
        (∀ i, vecMatMul (V i) E = V i) → vecMatMul (vecLinComb coeff V) E = vecLinComb coeff V := by
      intro t coeff V hV; funext j; unfold vecMatMul vecLinComb
      rw [CRing.finSum_congr (fun i => CRing.finSum_mul_right _ _), CRing.finSum_comm]
      apply CRing.finSum_congr; intro l
      rw [CRing.finSum_congr (fun i => CRing.mul_assoc (coeff l) (V l i) (E i j)),
          ← CRing.finSum_mul_left]
      exact congrArg (CRing.mul (coeff l)) (congrFun (hV l) j)
    have hcomb_ker : ∀ (t : Nat) (coeff : Fin t → K) (V : Fin t → Vec K d),
        (∀ i, vecMatMul (V i) E = vecZero d) → vecMatMul (vecLinComb coeff V) E = vecZero d := by
      intro t coeff V hV; funext j; unfold vecMatMul vecLinComb vecZero
      rw [CRing.finSum_congr (fun i => CRing.finSum_mul_right _ _), CRing.finSum_comm]
      rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun l => by
        rw [CRing.finSum_congr (fun i => CRing.mul_assoc (coeff l) (V l i) (E i j)),
            ← CRing.finSum_mul_left]
        have hv0 : CRing.finSum (fun i => CRing.mul (V l i) (E i j)) = CRing.zero := congrFun (hV l) j
        rw [hv0]; exact CRing.mul_zero _)]
      exact CRing.finSum_zero
    have hu1_im : vecMatMul u1 E = u1 := hcomb_im r c1 B1 hB1_im
    have hu2_ker : vecMatMul u2 E = vecZero d := hcomb_ker s c2 B2 hB2_ker
    have hadd0 : vecAdd u1 u2 = vecZero d := funext fun j => by
      change CRing.add (u1 j) (u2 j) = CRing.zero; rw [← hsplit_sum j]; exact hc j
    have hu1_zero : u1 = vecZero d := by
      have h1 := congrArg (fun v => vecMatMul v E) hadd0
      rw [hvm_add, hu1_im, hu2_ker, hvm_zero] at h1
      funext j; have := congrFun h1 j; unfold vecAdd vecZero at this; rw [CRing.add_zero] at this; exact this
    have hu2_zero : u2 = vecZero d := by
      funext j
      have h1 : CRing.add (u1 j) (u2 j) = CRing.zero := congrFun hadd0 j
      have h2 : u1 j = CRing.zero := congrFun hu1_zero j
      rw [h2, CRing.zero_add] at h1; exact h1
    have hc1_0 : ∀ i, c1 i = CRing.zero := hB1_ind c1 (fun j => congrFun hu1_zero j)
    have hc2_0 : ∀ l, c2 l = CRing.zero := hB2_ind c2 (fun j => congrFun hu2_zero j)
    intro i
    by_cases hi : i.val < r
    · exact hc1_0 ⟨i.val, hi⟩
    · have heq : (⟨r + (i.val - r), by omega⟩ : Fin (r + s)) = i := Fin.ext (by simp only; omega)
      rw [← heq]; exact hc2_0 ⟨i.val - r, by omega⟩
  -- Every v ∈ K^d lies in span(B) since v = v*E + (v - v*E)!
  have hB_span : ∀ v : Vec K d, InSpan B v := by
    intro v
    let v1 := vecMatMul v E
    let v2 : Vec K d := fun j => CRing.sub (v j) (v1 j)
    have hv1_im : ImE v1 := by show vecMatMul (vecMatMul v E) E = vecMatMul v E; rw [hvm_mul, hidem]
    have hv2_ker : KerE v2 := by
      show vecMatMul v2 E = vecZero d
      have hv2_eq : v2 = vecAdd v (vecScale (CRing.neg CRing.one) v1) := by
        funext j; unfold v2 vecAdd vecScale CRing.sub; rw [CRing.neg_one_mul]
      rw [hv2_eq, hvm_add, hvm_scale, hv1_im]
      funext j; unfold vecAdd vecScale vecZero; rw [CRing.neg_one_mul, CRing.add_right_neg]
    obtain ⟨c1, hc1⟩ := hB1_span v1 hv1_im
    obtain ⟨c2, hc2⟩ := hB2_span v2 hv2_ker
    refine ⟨fun i => if h : i.val < r then c1 ⟨i.val, h⟩ else c2 ⟨i.val - r, by omega⟩, ?_⟩
    intro j
    unfold vecLinComb
    rw [CRing.finSum_add_split]
    have hleft : CRing.finSum (fun i : Fin r => CRing.mul (if h : i.val < r then c1 ⟨i.val, h⟩ else c2 ⟨i.val - r, by omega⟩) (B ⟨i.val, by omega⟩ j)) = v1 j := by
      rw [hc1 j]; unfold vecLinComb; apply CRing.finSum_congr; intro i; dsimp [B]; simp [i.isLt]
    have hright : CRing.finSum (fun l : Fin s => CRing.mul (if h : r + l.val < r then c1 ⟨r + l.val, h⟩ else c2 ⟨r + l.val - r, by omega⟩) (B ⟨r + l.val, by omega⟩ j)) = v2 j := by
      rw [hc2 j]; unfold vecLinComb; apply CRing.finSum_congr; intro l; dsimp [B]
      have hnot : ¬ (r + l.val < r) := by omega
      simp only [hnot, dite_false]
      have hsub : (⟨r + l.val - r, by omega⟩ : Fin s) = l := Fin.ext (by simp only; omega)
      rw [hsub]
    rw [hleft, hright]
    dsimp [v2]; unfold CRing.sub
    rw [CRing.add_comm (v1 j), CRing.add_assoc, CRing.add_left_neg, CRing.add_zero]
  -- Show r + s = d!
  have hrs_le : r + s ≤ d := linIndep_le_dim B hB_ind
  have hd_le_rs : d ≤ r + s := by
    let eStd : Fin d → Vec K d := fun k j => if j = k then CRing.one else CRing.zero
    let coords : Fin d → Vec K (r + s) := fun k => Classical.choose (hB_span (eStd k))
    have hcoords : ∀ k j, eStd k j = vecLinComb (coords k) B j := fun k => Classical.choose_spec (hB_span (eStd k))
    have hcoords_ind : LinIndep coords := by
      intro a ha
      intro k
      have hsum0 : CRing.finSum (fun l : Fin d => CRing.mul (a l) (eStd l k)) = CRing.zero := by
        rw [CRing.finSum_congr (fun l => congrArg (CRing.mul (a l)) (hcoords l k))]
        unfold vecLinComb
        rw [CRing.finSum_congr (fun l => CRing.finSum_mul_left _ _), CRing.finSum_comm]
        rw [CRing.finSum_congr (g := fun _ => CRing.zero) (fun i => by
          rw [CRing.finSum_congr (fun l => (CRing.mul_assoc (a l) (coords l i) (B i k)).symm),
              ← CRing.finSum_mul_right]
          have hai : CRing.finSum (fun l => CRing.mul (a l) (coords l i)) = CRing.zero := ha i
          rw [hai, CRing.zero_mul])]
        exact CRing.finSum_zero
      have hsingle : (fun l : Fin d => CRing.mul (a l) (eStd l k))
                   = (fun l : Fin d => if l = k then a k else CRing.zero) := by
        funext l; dsimp [eStd]
        by_cases hlk : l = k
        · subst hlk; simp [CRing.mul_one]
        · have : k ≠ l := Ne.symm hlk; simp [hlk, this, CRing.mul_zero]
      rw [hsingle, CRing.finSum_single] at hsum0
      exact hsum0
    exact linIndep_le_dim coords hcoords_ind
  have hrs_eq : r + s = d := Nat.le_antisymm hrs_le hd_le_rs
  -- Show r > 0 (since E ≠ 0, some row of E is nonzero and lies in ImE!)
  have hr_pos : 0 < r := by
    apply Classical.byContradiction; intro hr0
    have hr_z : r = 0 := by omega
    apply hne0; apply Mat.ext; intro i j
    have hrow_im : ImE (E i) := by
      show vecMatMul (E i) E = E i
      funext l; exact congrFun (congrFun hidem i) l
    obtain ⟨c, hc⟩ := hB1_span (E i) hrow_im
    rw [hc j]; unfold vecLinComb
    have h0 : ∀ (t : Nat) (ht : t = 0) (f : Fin t → K), CRing.finSum f = CRing.zero := by
      intro t ht f; subst ht; rfl
    exact h0 r hr_z _
  let P : Mat K d := fun i j => B ⟨i.val, hrs_eq.symm ▸ i.isLt⟩ j
  let eStd : Fin d → Vec K d := fun k j => if j = k then CRing.one else CRing.zero
  let Q : Mat K d := fun k i => Classical.choose (hB_span (eStd k)) ⟨i.val, hrs_eq.symm ▸ i.isLt⟩
  have hQP : Mat.mul Q P = Mat.id d := by
    apply Mat.ext; intro k j
    have hspec : eStd k j = CRing.finSum (fun i : Fin (r + s) => CRing.mul (Classical.choose (hB_span (eStd k)) i) (B i j)) :=
      Classical.choose_spec (hB_span (eStd k)) j
    have hsum_cast : ∀ {m1 m2 : Nat} (hm : m1 = m2) (f : Fin m1 → K) (g : Fin m2 → K),
        (∀ i : Fin m1, f i = g ⟨i.val, hm ▸ i.isLt⟩) → CRing.finSum f = CRing.finSum g := by
      intro m1 m2 hm f g hfg; subst hm; exact CRing.finSum_congr hfg
    unfold Mat.mul Mat.id
    have hcast_eq : CRing.finSum (fun i : Fin d => CRing.mul (Q k i) (P i j)) =
                    CRing.finSum (fun i : Fin (r + s) => CRing.mul (Classical.choose (hB_span (eStd k)) i) (B i j)) :=
      (hsum_cast hrs_eq _ _ (fun _ => rfl)).symm
    rw [hcast_eq, ← hspec]
    dsimp [eStd]; by_cases hkj : k = j
    · subst hkj; simp
    · have : j ≠ k := Ne.symm hkj; simp [hkj, this]
  have hPQ : Mat.mul P Q = Mat.id d := by
    have hPQP : Mat.mul (Mat.mul P Q) P = P := by rw [Mat.mul_assoc, hQP, Mat.mul_id]
    apply Mat.ext; intro i j
    have hc0 : ∀ l : Fin (r + s), CRing.sub (Mat.mul P Q i ⟨l.val, hrs_eq ▸ l.isLt⟩)
        (Mat.id d i ⟨l.val, hrs_eq ▸ l.isLt⟩) = CRing.zero := by
      apply hB_ind
      intro col
      unfold vecLinComb
      have hsum_cast : ∀ {m1 m2 : Nat} (hm : m1 = m2) (f : Fin m1 → K) (g : Fin m2 → K),
          (∀ x : Fin m1, f x = g ⟨x.val, hm ▸ x.isLt⟩) → CRing.finSum f = CRing.finSum g := by
        intro m1 m2 hm f g hfg; subst hm; exact CRing.finSum_congr hfg
      rw [hsum_cast hrs_eq _ (fun l : Fin d => CRing.mul (CRing.sub (Mat.mul P Q i l) (Mat.id d i l)) (P l col))
            (fun _ => rfl)]
      have hdiff : ∀ l : Fin d, CRing.mul (CRing.sub (Mat.mul P Q i l) (Mat.id d i l)) (P l col) =
          CRing.add (CRing.mul (Mat.mul P Q i l) (P l col)) (CRing.neg (CRing.mul (Mat.id d i l) (P l col))) := by
        intro l; unfold CRing.sub; rw [CRing.right_distrib, CRing.neg_mul]
      rw [CRing.finSum_congr hdiff, CRing.finSum_add]
      have hneg_sum : ∀ (t : Nat) (f : Fin t → K),
          CRing.finSum (fun x => CRing.neg (f x)) = CRing.neg (CRing.finSum f) := by
        intro t f; induction t with
        | zero => exact CRing.neg_zero.symm
        | succ t iht => simp only [CRing.finSum]; rw [iht (fun x => f x.castSucc), CRing.neg_add]
      rw [hneg_sum]
      show CRing.add (Mat.mul (Mat.mul P Q) P i col) (CRing.neg (Mat.mul (Mat.id d) P i col)) = CRing.zero
      rw [hPQP, Mat.id_mul, CRing.add_right_neg]
    exact CRing.sub_eq_zero.mp (hc0 ⟨j.val, hrs_eq.symm ▸ j.isLt⟩)
  -- Finally, P * E = diagId d r * P, so P * E * Q = diagId d r * (P * Q) = diagId d r!
  have hPE : Mat.mul P E = Mat.mul (diagId d r) P := by
    apply Mat.ext; intro i j
    have hdiag_row : Mat.mul (diagId d r) P i j = if i.val < r then P i j else CRing.zero := by
      unfold Mat.mul diagId
      have hf : (fun k : Fin d => CRing.mul (if i = k ∧ i.val < r then CRing.one else CRing.zero) (P k j))
              = (fun k : Fin d => if k = i then (if i.val < r then P i j else CRing.zero) else CRing.zero) := by
        funext k
        by_cases hki : k = i
        · subst hki; by_cases hir : k.val < r <;> simp [hir, CRing.one_mul, CRing.zero_mul]
        · have : i ≠ k := Ne.symm hki; simp [hki, this, CRing.zero_mul]
      rw [hf, CRing.finSum_single]
    rw [hdiag_row]
    change vecMatMul (B ⟨i.val, hrs_eq.symm ▸ i.isLt⟩) E j = _
    dsimp [B, P]
    by_cases hir : i.val < r
    · simp only [hir, dite_true, ite_true]
      exact congrFun (hB1_im ⟨i.val, hir⟩) j
    · simp only [hir, dite_false, ite_false]
      exact congrFun (hB2_ker ⟨i.val - r, by omega⟩) j
  refine ⟨r, P, Q, hr_pos, hr_le, hPQ, hQP, ?_⟩
  rw [← Mat.mul_assoc, hPE, Mat.mul_assoc, hPQ, Mat.mul_id]

end VectorSpace

/-! ## Section 5: Finite Functions, Automata, Semigroup Core, and Burnside's Lemma -/

section AutomataAndCore

/-- Explicit list of all `Fin n` elements. -/
def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (allFin n).map Fin.castSucc ++ [Fin.last n]

theorem mem_allFin {n : Nat} (i : Fin n) : i ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [allFin, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases hi : i = Fin.last n
    · exact Or.inr hi
    · left
      have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
      exact ⟨⟨i.val, hlt⟩, ih _, Fin.ext rfl⟩

theorem nodup_allFin : ∀ n : Nat, (allFin n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    simp only [allFin]
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    · exact List.Pairwise.map Fin.castSucc (fun {a b} hne heq => hne (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq))) (nodup_allFin n)
    · intro a ha b hb heq
      simp only [List.mem_map] at ha
      simp only [List.mem_singleton] at hb
      obtain ⟨a', _, rfl⟩ := ha
      subst hb
      exact Nat.ne_of_lt a'.isLt (congrArg Fin.val heq)

/-- Explicit list of all functions `Fin m → Fin n`. -/
def allFuns (n : Nat) : (m : Nat) → List (Fin m → Fin n)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
    (allFuns n m).flatMap fun f =>
      (allFin n).map fun y =>
        fun i : Fin (m + 1) =>
          if h : i.val < m then f ⟨i.val, h⟩ else y

theorem mem_allFuns {m n : Nat} (g : Fin m → Fin n) : g ∈ allFuns n m := by
  induction m with
  | zero =>
    simp only [allFuns, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    refine ⟨fun i : Fin m => g i.castSucc, ih _, g (Fin.last m), mem_allFin _, ?_⟩
    funext i
    by_cases hi : i.val < m
    · simp only [hi, dite_true]; rfl
    · simp only [hi, dite_false]
      have hlt := i.isLt
      have hlast : (Fin.last m).val = m := rfl
      have : i = Fin.last m := Fin.ext (by omega)
      rw [this]

private def prefixSeq {α : Type u} (f : Nat → α) : Nat → List α
  | 0 => []
  | m + 1 => f m :: prefixSeq f m

/-- Pigeonhole on `Nat → α` when `α` is covered by a finite list `L`. -/
theorem exists_repeat_of_list {α : Type u} (L : List α) (f : Nat → α) (hf : ∀ k, f k ∈ L) :
    ∃ i j : Nat, i < j ∧ f i = f j := by
  have hlen : ∀ m, (prefixSeq f m).length = m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [prefixSeq, ih]
  have hsub : ∀ m x, x ∈ prefixSeq f m → x ∈ L := by
    intro m; induction m with
    | zero => intro _ h; exact False.elim (List.not_mem_nil h)
    | succ m ih =>
      intro x hx; simp only [prefixSeq, List.mem_cons] at hx
      cases hx with
      | inl h => rw [h]; exact hf m
      | inr h => exact ih x h
  have hnot_nodup : ¬ (prefixSeq f (L.length + 1)).Nodup := by
    intro hnd
    have hle : (prefixSeq f (L.length + 1)).length ≤ L.length := by
      -- Standard: if A.Nodup and A ⊆ L then A.length ≤ L.length
      have hcard : ∀ (A B : List α), A.Nodup → (∀ x, x ∈ A → x ∈ B) → A.length ≤ B.length := by
        intro A
        induction A with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a tl ihA =>
          intro B hndA hsubA
          have hmem : a ∈ B := hsubA a (List.mem_cons_self ..)
          -- Erase one occurrence of a from B using classical decidability
          letI : DecidableEq α := fun x y => Classical.propDecidable (x = y)
          have hB'_len : (B.erase a).length + 1 = B.length := by
            have := List.length_erase_of_mem hmem
            have hpos : 0 < B.length := List.length_pos_of_mem hmem
            omega
          have hnd_tl : tl.Nodup := (List.nodup_cons.mp hndA).2
          have ha_not_tl : a ∉ tl := (List.nodup_cons.mp hndA).1
          have hsub_tl : ∀ x, x ∈ tl → x ∈ B.erase a := by
            intro x hx
            have hne : x ≠ a := fun h => ha_not_tl (h ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr (hsubA x (List.mem_cons_of_mem a hx))
          have hih := ihA (B.erase a) hnd_tl hsub_tl
          simp only [List.length_cons]
          omega
      exact hcard (prefixSeq f (L.length + 1)) L hnd (hsub _)
    rw [hlen] at hle
    omega
  -- Extract indices i < j from ¬ (prefixSeq f m).Nodup
  have hex_dup : ∀ m, ¬ (prefixSeq f m).Nodup → ∃ i j : Nat, i < j ∧ f i = f j := by
    intro m; induction m with
    | zero => intro h; exact False.elim (h List.nodup_nil)
    | succ m ih =>
      intro hnd
      by_cases hmem : f m ∈ prefixSeq f m
      · have hfind : ∀ k, f m ∈ prefixSeq f k → ∃ i, i < k ∧ f i = f m := by
          intro k; induction k with
          | zero => intro h; exact False.elim (List.not_mem_nil h)
          | succ k ihk =>
            intro hk; simp only [prefixSeq, List.mem_cons] at hk
            cases hk with
            | inl h => exact ⟨k, Nat.lt_succ_self k, h.symm⟩
            | inr h => obtain ⟨i, hi, hfi⟩ := ihk h; exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
        obtain ⟨i, hi, hfi⟩ := hfind m hmem
        exact ⟨i, m, hi, hfi⟩
      · apply ih; intro hndm
        exact hnd (List.nodup_cons.mpr ⟨hmem, hndm⟩)
  exact hex_dup (L.length + 1) hnot_nodup

/-- Deterministic finite automaton on state set `Fin n`. -/
structure DFA (n : Nat) where
  Sigma : Type
  step : Sigma → Fin n → Fin n

namespace DFA

variable {n : Nat}

/-- Right action of a word `w : List A.Sigma` on a state `q : Fin n`. -/
def act (A : DFA n) : List A.Sigma → Fin n → Fin n
  | [], q => q
  | a :: w, q => A.act w (A.step a q)

theorem act_append (A : DFA n) (u v : List A.Sigma) (q : Fin n) :
    A.act (u ++ v) q = A.act v (A.act u q) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (A.step a q)

/-- Composition of transformations in right-action order: `(comp f g) q = g (f q)`. -/
def comp (f g : Fin n → Fin n) : Fin n → Fin n := fun q => g (f q)

def idFun (n : Nat) : Fin n → Fin n := fun q => q

/-- Iterated composition `f^m` (`m ≥ 0`). -/
def powFun (f : Fin n → Fin n) : Nat → (Fin n → Fin n)
  | 0 => idFun n
  | m + 1 => comp (powFun f m) f

theorem powFun_add (f : Fin n → Fin n) (a b : Nat) :
    powFun f (a + b) = comp (powFun f a) (powFun f b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, powFun, ih]; rfl

theorem comp_assoc (f g h : Fin n → Fin n) : comp (comp f g) h = comp f (comp g h) := rfl

/-- Transition monoid membership. -/
def InMonoid (A : DFA n) (f : Fin n → Fin n) : Prop :=
  ∃ w : List A.Sigma, ∀ q, A.act w q = f q

theorem idFun_inMonoid (A : DFA n) : InMonoid A (idFun n) :=
  ⟨[], fun _ => rfl⟩

theorem comp_inMonoid {A : DFA n} {f g : Fin n → Fin n} (hf : InMonoid A f) (hg : InMonoid A g) :
    InMonoid A (comp f g) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨u ++ v, fun q => ?_⟩
  rw [act_append, hu q, hv (f q)]; rfl

theorem powFun_inMonoid {A : DFA n} {f : Fin n → Fin n} (hf : InMonoid A f) (m : Nat) :
    InMonoid A (powFun f m) := by
  induction m with
  | zero => exact idFun_inMonoid A
  | succ m ih => exact comp_inMonoid ih hf

/-- Reset transformation (constant map). -/
def IsReset (f : Fin n → Fin n) : Prop := ∀ p q : Fin n, f p = f q

theorem isReset_comp_left {f g : Fin n → Fin n} (hf : IsReset f) : IsReset (comp f g) :=
  fun p q => congrArg g (hf p q)

theorem isReset_comp_right {f g : Fin n → Fin n} (hg : IsReset g) : IsReset (comp f g) :=
  fun p q => hg (f p) (f q)

def IsSynchronizing (A : DFA n) : Prop := ∃ f, InMonoid A f ∧ IsReset f

/-- Congruence on `A`. -/
structure IsCongruence (A : DFA n) (R : Fin n → Fin n → Prop) : Prop where
  refl : ∀ q, R q q
  symm : ∀ {p q}, R p q → R q p
  trans : ∀ {p q r}, R p q → R q r → R p r
  compat : ∀ (a : A.Sigma) {p q}, R p q → R (A.step a p) (A.step a q)

theorem IsCongruence.compat_word {A : DFA n} {R : Fin n → Fin n → Prop} (hR : IsCongruence A R) :
    ∀ (w : List A.Sigma) {p q}, R p q → R (A.act w p) (A.act w q)
  | [], _, _, h => h
  | a :: w, _, _, h => hR.compat_word w (hR.compat a h)

theorem IsCongruence.compat_monoid {A : DFA n} {R : Fin n → Fin n → Prop} (hR : IsCongruence A R)
    {f : Fin n → Fin n} (hf : InMonoid A f) {p q} (hpq : R p q) : R (f p) (f q) := by
  obtain ⟨w, hw⟩ := hf
  rw [← hw p, ← hw q]
  exact hR.compat_word w hpq

def IsTrivialCong (R : Fin n → Fin n → Prop) : Prop := ∀ p q, R p q ↔ p = q
def IsUniversalCong (R : Fin n → Fin n → Prop) : Prop := ∀ p q, R p q

def IsSimpleDFA (A : DFA n) : Prop :=
  ∀ R, IsCongruence A R → IsTrivialCong R ∨ IsUniversalCong R

def HasMonolith (A : DFA n) : Prop :=
  ∃ σ, IsCongruence A σ ∧ ¬ IsTrivialCong σ ∧
    ∀ θ, IsCongruence A θ → ¬ IsTrivialCong θ → ∀ p q, σ p q → θ p q

def IsQuasiSimple (A : DFA n) : Prop :=
  ¬ IsSimpleDFA A ∧
  ∃ σ, IsCongruence A σ ∧ ¬ IsTrivialCong σ ∧
    (∀ θ, IsCongruence A θ → ¬ IsTrivialCong θ → ∀ p q, σ p q → θ p q) ∧
    (∀ f, InMonoid A f → (∀ p q, σ p q → f p = f q) → IsReset f)

/-- Every transformation has an idempotent positive power! -/
theorem exists_idempotent_pow (f : Fin n → Fin n) :
    ∃ m : Nat, 0 < m ∧ comp (powFun f m) (powFun f m) = powFun f m := by
  obtain ⟨i, j, hij, hfeq⟩ := exists_repeat_of_list (allFuns n n) (fun k => powFun f (k + 1)) (fun _ => mem_allFuns _)
  let d := j - i
  have hd : 0 < d := by omega
  -- f^(i+1) = f^(i+1+d), hence by induction f^(i+1 + t*d) = f^(i+1) for all t,
  -- so for m = (i + 1) * d > 0: f^(2m) = f^(m + (i+1)*d) = f^m!
  have hshift : ∀ a, i + 1 ≤ a → powFun f (a + d) = powFun f a := by
    intro a ha
    have h1 : a = (i + 1) + (a - (i + 1)) := by omega
    have h2 : a + d = (j + 1) + (a - (i + 1)) := by omega
    rw [h2, powFun_add, ← hfeq, ← powFun_add, ← h1]
  have hmult : ∀ t a, i + 1 ≤ a → powFun f (a + t * d) = powFun f a := by
    intro t; induction t with
    | zero => intro a _; simp
    | succ t iht =>
      intro a ha
      have heq : a + (t + 1) * d = (a + t * d) + d := by rw [Nat.succ_mul]; omega
      rw [heq, hshift (a + t * d) (by omega), iht a ha]
  let m := (i + 1) * d
  have hm_pos : 0 < m := Nat.mul_pos (Nat.succ_pos i) hd
  have hm_ge : i + 1 ≤ m := by
    have : (i + 1) * 1 ≤ (i + 1) * d := Nat.mul_le_mul_left (i + 1) hd
    omega
  refine ⟨m, hm_pos, ?_⟩
  rw [← powFun_add, hmult (i + 1) m hm_ge]

/-- Two-sided ideal of `M(A)` containing `Syn(A)`. -/
structure Ideal (A : DFA n) (J : (Fin n → Fin n) → Prop) : Prop where
  inMonoid : ∀ f, J f → InMonoid A f
  containsReset : ∀ f, InMonoid A f → IsReset f → J f
  mul_left : ∀ f g, InMonoid A f → J g → J (comp f g)
  mul_right : ∀ f g, J f → InMonoid A g → J (comp f g)

def IsNonzeroIdeal (A : DFA n) (J : (Fin n → Fin n) → Prop) : Prop :=
  Ideal A J ∧ ∃ f, J f ∧ ¬ IsReset f

def IsZeroMinimalIdeal (A : DFA n) (K : (Fin n → Fin n) → Prop) : Prop :=
  IsNonzeroIdeal A K ∧ ∀ J, IsNonzeroIdeal A J → (∀ f, J f → K f) → ∀ f, K f → J f

/-- Every synchronizing automaton with `n ≥ 2` has a nonzero `0`-minimal ideal `K` in `M(A) / Syn(A)`. -/
theorem exists_zero_minimal_ideal (A : DFA n) (hn : 2 ≤ n) :
    ∃ K : (Fin n → Fin n) → Prop, IsZeroMinimalIdeal A K := by
  letI := Classical.propDecidable
  let count (J : (Fin n → Fin n) → Prop) : Nat := ((allFuns n n).filter (fun f => decide (J f))).length
  have hstrict : ∀ (J1 J2 : (Fin n → Fin n) → Prop),
      (∀ f, J1 f → J2 f) → (∃ f, J2 f ∧ ¬ J1 f) → count J1 < count J2 := by
    intro J1 J2 hsub ⟨f0, hf2, hnf1⟩
    -- Prove on any list L with f0 ∈ L: (L.filter p1).length < (L.filter p2).length
    have hfilt : ∀ (L : List (Fin n → Fin n)) (p1 p2 : (Fin n → Fin n) → Bool),
        (∀ x, p1 x = true → p2 x = true) →
        (∃ x ∈ L, p2 x = true ∧ p1 x = false) →
        (L.filter p1).length < (L.filter p2).length := by
      intro L
      induction L with
      | nil => intro _ _ _ ⟨_, hx, _⟩; exact False.elim (List.not_mem_nil hx)
      | cons a tl ih =>
        intro p1 p2 hle ⟨x, hx, hp2x, hp1x⟩
        have hle_tl : (tl.filter p1).length ≤ (tl.filter p2).length := by
          clear ih hx hp2x hp1x x
          induction tl with
          | nil => exact Nat.le_refl 0
          | cons b bs ihb =>
            simp only [List.filter_cons]
            cases hb1 : p1 b <;> cases hb2 : p2 b
            · simp only [Bool.false_eq_true, ite_false]; exact ihb
            · simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; exact Nat.le_succ_of_le ihb
            · exact False.elim (Bool.false_ne_true (hb2.symm.trans (hle b hb1)))
            · simp only [ite_true, List.length_cons]; exact Nat.succ_le_succ ihb
        simp only [List.filter_cons]
        cases ha1 : p1 a <;> cases ha2 : p2 a
        · simp only [Bool.false_eq_true, ite_false]
          simp only [List.mem_cons] at hx
          cases hx with
          | inl h => subst h; rw [hp2x] at ha2; exact False.elim (Bool.false_ne_true ha2.symm)
          | inr h => exact ih p1 p2 hle ⟨x, h, hp2x, hp1x⟩
        · simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; exact Nat.lt_succ_of_le hle_tl
        · exact False.elim (Bool.false_ne_true (ha2.symm.trans (hle a ha1)))
        · simp only [ite_true, List.length_cons]
          simp only [List.mem_cons] at hx
          cases hx with
          | inl h => subst h; rw [hp1x] at ha1; exact False.elim (Bool.false_ne_true ha1)
          | inr h =>
            exact Nat.succ_lt_succ (ih p1 p2 hle ⟨x, h, hp2x, hp1x⟩)
    exact hfilt (allFuns n n) (fun f => decide (J1 f)) (fun f => decide (J2 f))
      (fun x hx => decide_eq_true (hsub x (of_decide_eq_true hx)))
      ⟨f0, mem_allFuns f0, decide_eq_true hf2, decide_eq_false hnf1⟩
  -- Strong induction on `count J` starting from `J = InMonoid A`
  have hall_nz : IsNonzeroIdeal A (InMonoid A) := by
    refine ⟨⟨fun _ h => h, fun _ h _ => h, fun _ _ hf hg => comp_inMonoid hf hg,
             fun _ _ hf hg => comp_inMonoid hf hg⟩, idFun n, idFun_inMonoid A, ?_⟩
    intro hres
    have h0 : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn
    have h1 : 1 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hn
    have h01 := hres ⟨0, h0⟩ ⟨1, h1⟩
    have := congrArg Fin.val h01; simp [idFun] at this
  suffices ∀ c : Nat, ∀ J, IsNonzeroIdeal A J → count J = c → ∃ K, IsZeroMinimalIdeal A K by
    exact this (count (InMonoid A)) (InMonoid A) hall_nz rfl
  intro c
  refine Nat.strongRecOn (motive := fun c => ∀ J, IsNonzeroIdeal A J → count J = c → ∃ K, IsZeroMinimalIdeal A K) c ?_
  intro c ih J hJ hcnt
  by_cases hmin : ∀ J', IsNonzeroIdeal A J' → (∀ f, J' f → J f) → ∀ f, J f → J' f
  · exact ⟨J, hJ, hmin⟩
  · have hex : ∃ J', IsNonzeroIdeal A J' ∧ (∀ f, J' f → J f) ∧ ∃ f, J f ∧ ¬ J' f := by
      apply Classical.byContradiction; intro hno
      apply hmin; intro J' hJ' hsub f hf
      apply Classical.byContradiction; intro hnf
      exact hno ⟨J', hJ', hsub, f, hf, hnf⟩
    obtain ⟨J', hJ', hsub, hdiff⟩ := hex
    have hlt : count J' < c := hcnt ▸ hstrict J' J hsub hdiff
    exact ih (count J') hlt J' hJ' rfl

/-- If `K` is a `0`-minimal ideal of `M(A) / Syn(A)` with `K^2 ⊈ Syn(A)`, then:
    1) `K` has a non-reset idempotent `e ∈ K`,
    2) `G_e = {g ∈ e K e : ¬ IsReset g}` is a finite group with identity `e`! -/
theorem core_idempotent_and_group (A : DFA n) (K : (Fin n → Fin n) → Prop)
    (hK : IsZeroMinimalIdeal A K)
    (hK2 : ∃ x y, K x ∧ K y ∧ ¬ IsReset (comp x y)) :
    ∃ e : Fin n → Fin n, K e ∧ ¬ IsReset e ∧ comp e e = e ∧
      (∀ g, K g → ¬ IsReset g → comp e g = g → comp g e = g →
        ∃ ginv, K ginv ∧ ¬ IsReset ginv ∧ comp e ginv = ginv ∧ comp ginv e = ginv ∧
                comp g ginv = e ∧ comp ginv g = e) ∧
      (∀ g1 g2, K g1 → ¬ IsReset g1 → comp e g1 = g1 → comp g1 e = g1 →
                K g2 → ¬ IsReset g2 → comp e g2 = g2 → comp g2 e = g2 →
                ¬ IsReset (comp g1 g2)) := by
  -- Step 1: For every non-reset x ∈ K, K x K = K (i.e. ∀ z ∈ K, ¬ IsReset z → ∃ u v ∈ K, u x v = z)!
  have hKxK : ∀ x, K x → ¬ IsReset x → ∀ z, K z → ¬ IsReset z → ∃ u v, K u ∧ K v ∧ comp (comp u x) v = z := by
    intro x hx hnx
    -- First show M x M = K
    let MxM : (Fin n → Fin n) → Prop := fun z =>
      (InMonoid A z ∧ IsReset z) ∨ ∃ a b, InMonoid A a ∧ InMonoid A b ∧ comp (comp a x) b = z
    have hMxM_ideal : IsNonzeroIdeal A MxM := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, x, Or.inr ⟨idFun n, idFun n, idFun_inMonoid A, idFun_inMonoid A, rfl⟩, hnx⟩
      · intro z hz; cases hz with
        | inl h => exact h.1
        | inr h => obtain ⟨a, b, ha, hb, rfl⟩ := h; exact comp_inMonoid (comp_inMonoid ha (hK.1.1.inMonoid x hx)) hb
      · intro z hz hr; exact Or.inl ⟨hz, hr⟩
      · intro f g hf hg; cases hg with
        | inl h => exact Or.inl ⟨comp_inMonoid hf h.1, isReset_comp_right h.2⟩
        | inr h =>
          obtain ⟨a, b, ha, hb, rfl⟩ := h
          exact Or.inr ⟨comp f a, b, comp_inMonoid hf ha, hb, rfl⟩
      · intro f g hf hg; cases hf with
        | inl h => exact Or.inl ⟨comp_inMonoid h.1 hg, isReset_comp_left h.2⟩
        | inr h =>
          obtain ⟨a, b, ha, hb, rfl⟩ := h
          exact Or.inr ⟨a, comp b g, ha, comp_inMonoid hb hg, rfl⟩
    have hMxM_sub : ∀ z, MxM z → K z := by
      intro z hz; cases hz with
      | inl h => exact hK.1.1.containsReset z h.1 h.2
      | inr h =>
        obtain ⟨a, b, ha, hb, rfl⟩ := h
        exact hK.1.1.mul_right _ b (hK.1.1.mul_left a x ha hx) hb
    have hMxM_eq : ∀ z, K z → MxM z := hK.2 MxM hMxM_ideal hMxM_sub
    -- Also K^2 = K (since K^2 is a nonzero ideal contained in K)!
    let K2 : (Fin n → Fin n) → Prop := fun z =>
      (InMonoid A z ∧ IsReset z) ∨ ∃ a b, K a ∧ K b ∧ comp a b = z
    have hK2_ideal : IsNonzeroIdeal A K2 := by
      obtain ⟨x0, y0, hx0, hy0, hxy0⟩ := hK2
      refine ⟨⟨?_, ?_, ?_, ?_⟩, comp x0 y0, Or.inr ⟨x0, y0, hx0, hy0, rfl⟩, hxy0⟩
      · intro z hz; cases hz with
        | inl h => exact h.1
        | inr h => obtain ⟨a, b, ha, hb, rfl⟩ := h; exact comp_inMonoid (hK.1.1.inMonoid a ha) (hK.1.1.inMonoid b hb)
      · intro z hz hr; exact Or.inl ⟨hz, hr⟩
      · intro f g hf hg; cases hg with
        | inl h => exact Or.inl ⟨comp_inMonoid hf h.1, isReset_comp_right h.2⟩
        | inr h => obtain ⟨a, b, ha, hb, rfl⟩ := h; exact Or.inr ⟨comp f a, b, hK.1.1.mul_left f a hf ha, hb, rfl⟩
      · intro f g hf hg; cases hf with
        | inl h => exact Or.inl ⟨comp_inMonoid h.1 hg, isReset_comp_left h.2⟩
        | inr h => obtain ⟨a, b, ha, hb, rfl⟩ := h; exact Or.inr ⟨a, comp b g, ha, hK.1.1.mul_right b g hb hg, rfl⟩
    have hK2_sub : ∀ z, K2 z → K z := by
      intro z hz; cases hz with
      | inl h => exact hK.1.1.containsReset z h.1 h.2
      | inr h => obtain ⟨a, b, ha, hb, rfl⟩ := h; exact hK.1.1.mul_right a b ha (hK.1.1.inMonoid b hb)
    have hK2_eq : ∀ z, K z → K2 z := hK.2 K2 hK2_ideal hK2_sub
    -- Now for any non-reset z ∈ K: z ∈ K2 => z = p q (p, q ∈ K), and q ∈ K2 => q = r s (r, s ∈ K),
    -- so z = p r s with r non-reset, and r ∈ MxM => r = a x b => z = (p a) x (b s) with p a, b s ∈ K!
    intro z hz hnz
    cases hK2_eq z hz with
    | inl h => exact False.elim (hnz h.2)
    | inr h =>
      obtain ⟨p, q, hp, hq, rfl⟩ := h
      have hnq : ¬ IsReset q := fun hr => hnz (isReset_comp_right hr)
      cases hK2_eq q hq with
      | inl h => exact False.elim (hnq h.2)
      | inr h =>
        obtain ⟨r, s, hr, hs, rfl⟩ := h
        have hnr : ¬ IsReset r := fun hrr => hnq (isReset_comp_left hrr)
        cases hMxM_eq r hr with
        | inl h => exact False.elim (hnr h.2)
        | inr h =>
          obtain ⟨a, b, ha, hb, rfl⟩ := h
          exact ⟨comp p a, comp b s, hK.1.1.mul_right p a hp ha, hK.1.1.mul_left b s hb hs, rfl⟩
  -- Step 2: Existence of a non-reset idempotent e ∈ K!
  obtain ⟨x0, hx0, hnx0⟩ := hK.1.2
  obtain ⟨u0, v0, hu0, hv0, huv0⟩ := hKxK x0 hx0 hnx0 x0 hx0 hnx0
  -- Let a = comp u0 x0 ∈ K. Then a^m * x0 * v0^m = x0 (wait: (u0 x0) x0? No, u0 (x0 v0) = x0!)
  -- In right-action order: comp (comp u0 x0) v0 = x0 means u0 · x0 · v0 = x0!
  -- Wait: comp (comp u0 x0) v0 = x0 => by induction, (u0)^m · x0 · (v0)^m = x0!
  -- So (u0)^m is NEVER reset for any m ≥ 1!
  have hu0_pow_nr : ∀ m, 0 < m → ¬ IsReset (powFun u0 m) := by
    have hiter : ∀ m, comp (comp (powFun u0 m) x0) (powFun v0 m) = x0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        have h1 : powFun u0 (m + 1) = comp (powFun u0 m) u0 := rfl
        have h2 : powFun v0 (m + 1) = comp v0 (powFun v0 m) := by
          have : m + 1 = 1 + m := by omega
          rw [this, powFun_add]; rfl
        rw [h1, h2]
        change comp (comp (powFun u0 m) (comp (comp u0 x0) v0)) (powFun v0 m) = x0
        rw [huv0]; exact ih
    intro m _ hres
    exact hnx0 (hiter m ▸ isReset_comp_left (isReset_comp_left hres))
  obtain ⟨m, hm_pos, hm_idem⟩ := exists_idempotent_pow u0
  let e := powFun u0 m
  have he_K : K e := by
    cases m with
    | zero => omega
    | succ m' =>
      exact hK.1.1.mul_left (powFun u0 m') u0 (powFun_inMonoid (hK.1.1.inMonoid u0 hu0) m') hu0
  have he_nr : ¬ IsReset e := hu0_pow_nr m hm_pos
  -- Step 3: Local group G_e!
  have hright_all : ∀ g, K g → ¬ IsReset g → comp e g = g → comp g e = g →
      ∃ gr, K gr ∧ ¬ IsReset gr ∧ comp e gr = gr ∧ comp gr e = gr ∧ comp g gr = e := by
    intro g hg hng heg hge
    obtain ⟨u, v, hu, hv, huv⟩ := hKxK g hg hng e he_K he_nr
    let u' := comp (comp e u) e
    let v' := comp (comp e v) e
    have huv' : comp (comp u' g) v' = e := by
      change comp (comp (comp (comp e u) (comp e g)) (comp e v)) e = e
      rw [heg]
      have h3 : comp (comp (comp (comp e u) g) e) (comp v e) = comp (comp e (comp (comp u g) v)) e := by
        change comp (comp (comp e u) (comp g e)) (comp v e) = comp (comp e (comp (comp u g) v)) e
        rw [hge]; rfl
      exact (h3.trans (by rw [huv, hm_idem, hm_idem]))
    let gv := comp g v'
    obtain ⟨t, ht_pos, ht_idem⟩ := exists_idempotent_pow gv
    let f := powFun gv t
    have hf_iter : comp (powFun u' t) f = e := by
      have hpow_pos : ∀ s, 0 < s → comp (powFun u' s) (powFun gv s) = e := by
        intro s; induction s with
        | zero => intro h; omega
        | succ s ihs =>
          intro _
          cases s with
          | zero => exact huv'
          | succ s' =>
            have h1 : powFun u' (s' + 2) = comp (powFun u' (s' + 1)) u' := rfl
            have h2 : powFun gv (s' + 2) = comp gv (powFun gv (s' + 1)) := by
              have : s' + 2 = 1 + (s' + 1) := by omega
              rw [this, powFun_add]; rfl
            rw [h1, h2]
            change comp (comp (powFun u' (s' + 1)) (comp u' gv)) (powFun gv (s' + 1)) = e
            have hu'gv : comp u' gv = e := huv'
            rw [hu'gv]
            have hu'e : comp (powFun u' (s' + 1)) e = powFun u' (s' + 1) := by
              change comp (powFun u' s') (comp (comp e u) (comp e e)) = comp (powFun u' s') (comp (comp e u) e)
              rw [hm_idem]
            rw [hu'e]
            exact ihs (Nat.succ_pos s')
      exact hpow_pos t ht_pos
    have hef : comp e f = f := by
      cases t with
      | zero => omega
      | succ t' =>
        have h1 : powFun gv (t' + 1) = comp gv (powFun gv t') := by
          have : t' + 1 = 1 + t' := by omega
          rw [this, powFun_add]; rfl
        rw [show f = powFun gv (t' + 1) from rfl, h1]
        change comp (comp (comp e g) v') (powFun gv t') = comp (comp g v') (powFun gv t')
        rw [heg]
    have hf_eq_e : f = e := by
      have h1 : comp e f = e := by rw [← hf_iter, comp_assoc, ht_idem]
      exact hef.symm.trans h1
    cases t with
    | zero => omega
    | succ t' =>
      let gr := comp v' (powFun gv t')
      have hgr_K : K gr :=
        hK.1.1.mul_right v' (powFun gv t')
          (hK.1.1.mul_right (comp e v) e (hK.1.1.mul_left e v (hK.1.1.inMonoid e he_K) hv) (hK.1.1.inMonoid e he_K))
          (powFun_inMonoid (comp_inMonoid (hK.1.1.inMonoid g hg) (comp_inMonoid (comp_inMonoid (hK.1.1.inMonoid e he_K) (hK.1.1.inMonoid v hv)) (hK.1.1.inMonoid e he_K))) t')
      have hegr : comp e gr = gr := by
        change comp (comp (comp e e) v) (comp e (powFun gv t')) = comp (comp (comp e v) e) (powFun gv t')
        rw [hm_idem]; rfl
      have hgre : comp gr e = gr := by
        cases t' with
        | zero =>
          change comp (comp (comp e v) (comp e e)) (idFun n) = comp (comp (comp e v) e) (idFun n)
          rw [hm_idem]
        | succ t'' =>
          have hgv_e : comp gv e = gv := by
            change comp g (comp (comp e v) (comp e e)) = comp g (comp (comp e v) e)
            rw [hm_idem]
          change comp (comp v' (powFun gv t'')) (comp gv e) = comp (comp v' (powFun gv t'')) gv
          rw [hgv_e]
      have hggr : comp g gr = e := by
        have h1 : comp g gr = powFun gv (t' + 1) := by
          have : t' + 1 = 1 + t' := by omega
          rw [this, powFun_add]; rfl
        rw [h1]; exact hf_eq_e
      have hngr : ¬ IsReset gr := fun hr => he_nr (hggr ▸ isReset_comp_right hr)
      exact ⟨gr, hgr_K, hngr, hegr, hgre, hggr⟩
  have hinv : ∀ g, K g → ¬ IsReset g → comp e g = g → comp g e = g →
      ∃ ginv, K ginv ∧ ¬ IsReset ginv ∧ comp e ginv = ginv ∧ comp ginv e = ginv ∧
              comp g ginv = e ∧ comp ginv g = e := by
    intro g hg hng heg hge
    obtain ⟨gr, hgr_K, hngr, hegr, hgre, hggr⟩ := hright_all g hg hng heg hge
    obtain ⟨gr2, _, _, hegr2, _, hgrgr2⟩ := hright_all gr hgr_K hngr hegr hgre
    have hgr2_eq : gr2 = g := by
      have h1 : comp (comp g gr) gr2 = comp g (comp gr gr2) := rfl
      rw [hggr, hgrgr2, hegr2, hge] at h1
      exact h1
    rw [hgr2_eq] at hgrgr2
    exact ⟨gr, hgr_K, hngr, hegr, hgre, hggr, hgrgr2⟩
  refine ⟨e, he_K, he_nr, hm_idem, hinv, ?_⟩
  intro g1 g2 hg1 hng1 heg1 hg1e hg2 hng2 heg2 hg2e hres
  obtain ⟨g1i, _, _, _, _, _, hg1ig1⟩ := hinv g1 hg1 hng1 heg1 hg1e
  obtain ⟨g2i, _, _, _, _, hg2g2i, _⟩ := hinv g2 hg2 hng2 heg2 hg2e
  have h1 : comp (comp g1i (comp g1 g2)) g2i = e := by
    change comp (comp (comp g1i g1) g2) g2i = e
    rw [hg1ig1, heg2, hg2g2i]
  exact he_nr (h1 ▸ isReset_comp_left (isReset_comp_right hres))

/-- Burnside's lemma (existence of a fixed-point-free element):
    If a finite group `G` (represented by a `Nodup` list `Glist` of transformations on `Fin n`)
    acts transitively on a finite set `F` (represented by a `Nodup` list `Flist` of length `≥ 2`),
    then there exists `g ∈ Glist` with no fixed points in `Flist`! -/
theorem exists_derangement_of_transitive
    (Glist : List (Fin n → Fin n)) (Flist : List (Fin n))
    (hG_nodup : Glist.Nodup) (hF_nodup : Flist.Nodup)
    (hF_ge2 : 2 ≤ Flist.length)
    (e : Fin n → Fin n) (he_mem : e ∈ Glist) (he_fix : ∀ x ∈ Flist, e x = x)
    (hG_act : ∀ g ∈ Glist, ∀ x ∈ Flist, g x ∈ Flist)
    (hG_mul : ∀ g1 ∈ Glist, ∀ g2 ∈ Glist, comp g1 g2 ∈ Glist)
    (hG_id : ∀ g ∈ Glist, comp g e = g)
    (hG_inv : ∀ g ∈ Glist, ∃ gi ∈ Glist, comp g gi = e ∧ comp gi g = e)
    (hTrans : ∀ x ∈ Flist, ∀ y ∈ Flist, ∃ g ∈ Glist, g x = y) :
    ∃ g ∈ Glist, ∀ x ∈ Flist, g x ≠ x := by
  -- Count pairs (g, x) ∈ Glist × Flist with g x = x in two ways!
  -- Way 1: ∑_{x ∈ Flist} |Stab(x)|. By transitivity, every |Stab(x)| * |Flist| = |Glist|!
  -- Way 2: ∑_{g ∈ Glist} |Fix(g)|.
  -- Since e ∈ Glist has |Fix(e)| = |Flist| ≥ 2, if every g ∈ Glist had |Fix(g)| ≥ 1,
  -- then ∑_{g ∈ Glist} |Fix(g)| ≥ |Glist| + (|Flist| - 1) > |Glist|!
  -- Wait: ∑_{x ∈ Flist} |Stab(x)| = |Glist| (since |Flist| * |Stab(x)| = |Glist|)!
  -- So |Flist| * (∑_{g ∈ Glist} |Fix(g)|) = |Flist| * |Glist| => ∑_{g ∈ Glist} |Fix(g)| = |Glist|!
  -- Contradiction!
  let fixCnt (g : Fin n → Fin n) : Nat := (Flist.filter (fun x => decide (g x = x))).length
  let stabCnt (x : Fin n) : Nat := (Glist.filter (fun g => decide (g x = x))).length
  let listSum {α : Type} (L : List α) (f : α → Nat) : Nat :=
    L.foldl (fun acc a => acc + f a) 0
  have hfold_add : ∀ {α : Type} (L : List α) (f : α → Nat) (init : Nat),
      L.foldl (fun acc a => acc + f a) init = init + listSum L f := by
    intro α L f
    induction L with
    | nil => intro init; simp [listSum]
    | cons a tl ih =>
      intro init
      simp only [List.foldl_cons, listSum, Nat.zero_add]
      rw [ih (init + f a), ih (f a)]; omega
  have hsum_cons : ∀ {α : Type} (a : α) (tl : List α) (f : α → Nat),
      listSum (a :: tl) f = f a + listSum tl f := by
    intro α a tl f; simp only [listSum, List.foldl_cons, Nat.zero_add]; exact hfold_add tl f (f a)
  have hsum_congr : ∀ {α : Type} (L : List α) (f g : α → Nat),
      (∀ x ∈ L, f x = g x) → listSum L f = listSum L g := by
    intro α L; induction L with
    | nil => intros; rfl
    | cons a tl ih =>
      intro f g hfg
      rw [hsum_cons, hsum_cons, hfg a (List.mem_cons_self ..),
          ih f g (fun x hx => hfg x (List.mem_cons_of_mem a hx))]
  have hsum_comm : ∀ {α β : Type} (A : List α) (B : List β) (f : α → β → Nat),
      listSum A (fun a => listSum B (fun b => f a b)) = listSum B (fun b => listSum A (fun a => f a b)) := by
    intro α β A B f
    induction A with
    | nil =>
      have hzero : ∀ (M : List β), listSum M (fun b => listSum ([] : List α) (fun a => f a b)) = 0 := by
        intro M; induction M with
        | nil => rfl
        | cons b bs ihb => rw [hsum_cons, ihb]; rfl
      exact (hzero B).symm
    | cons a tl ih =>
      rw [hsum_cons, ih]
      have hadd : ∀ (L : List β) (u v : β → Nat),
          listSum L (fun b => u b + v b) = listSum L u + listSum L v := by
        intro L u v; induction L with
        | nil => rfl
        | cons b bs ihb => rw [hsum_cons, hsum_cons, hsum_cons, ihb]; omega
      rw [← hadd]
      apply hsum_congr; intro b _; rw [hsum_cons]
  have hfilt_sum : ∀ {α : Type} (L : List α) (p : α → Bool),
      (L.filter p).length = listSum L (fun a => if p a then 1 else 0) := by
    intro α L p; induction L with
    | nil => rfl
    | cons a tl ih =>
      rw [List.filter_cons, hsum_cons]
      cases p a <;> simp [ih]; omega
  -- Double counting: ∑_{g ∈ Glist} fixCnt g = ∑_{x ∈ Flist} stabCnt x
  have hdouble : listSum Glist fixCnt = listSum Flist stabCnt := by
    have h1 : listSum Glist fixCnt = listSum Glist (fun g => listSum Flist (fun x => if decide (g x = x) then 1 else 0)) :=
      hsum_congr Glist _ _ (fun g _ => hfilt_sum Flist _)
    have h2 : listSum Flist stabCnt = listSum Flist (fun x => listSum Glist (fun g => if decide (g x = x) then 1 else 0)) :=
      hsum_congr Flist _ _ (fun x _ => hfilt_sum Glist _)
    rw [h1, h2, hsum_comm]
  -- Orbit-stabilizer: for every x ∈ Flist, |Glist| = |Flist| * stabCnt x!
  have horbit_stab : ∀ x ∈ Flist, Glist.length = Flist.length * stabCnt x := by
    intro x hx
    -- Partition Glist by y = g x ∈ Flist:
    -- |Glist| = ∑_{y ∈ Flist} |{g ∈ Glist | g x = y}|, and each fiber has size = stabCnt x!
    have hpart : Glist.length = listSum Flist (fun y => (Glist.filter (fun g => decide (g x = y))).length) := by
      have h1 : listSum Flist (fun y => (Glist.filter (fun g => decide (g x = y))).length)
              = listSum Glist (fun g => listSum Flist (fun y => if decide (g x = y) then 1 else 0)) := by
        rw [hsum_comm]; apply hsum_congr; intro y _; exact hfilt_sum Glist _
      rw [h1]
      have hone : ∀ g ∈ Glist, listSum Flist (fun y => if decide (g x = y) then 1 else 0) = 1 := by
        intro g hg
        have hmem : g x ∈ Flist := hG_act g hg x hx
        -- In a Nodup list containing a, ∑_{y ∈ L} (if a = y then 1 else 0) = 1!
        have hcnt1 : ∀ (L : List (Fin n)) (a : Fin n), L.Nodup → a ∈ L →
            listSum L (fun y => if decide (a = y) then 1 else 0) = 1 := by
          intro L a; induction L with
          | nil => intro _ h; exact False.elim (List.not_mem_nil h)
          | cons b bs ihb =>
            intro hnd hmemL
            rw [hsum_cons]
            obtain ⟨hb_not, hnd_bs⟩ := List.nodup_cons.mp hnd
            by_cases hab : a = b
            · subst hab
              have h0 : listSum bs (fun y => if decide (a = y) then 1 else 0) = 0 := by
                have hzero : ∀ (M : List (Fin n)), (∀ y ∈ M, a ≠ y) →
                    listSum M (fun y => if decide (a = y) then 1 else 0) = 0 := by
                  intro M; induction M with
                  | nil => intro _; rfl
                  | cons c cs ihc =>
                    intro hc; rw [hsum_cons, ihc (fun y hy => hc y (List.mem_cons_of_mem c hy))]
                    have hne := hc c (List.mem_cons_self ..)
                    simp [hne]
                exact hzero bs (fun y hy h => hb_not (h ▸ hy))
              rw [h0]
              simp
            · have hmem_bs : a ∈ bs := by
                simp only [List.mem_cons] at hmemL
                cases hmemL with
                | inl h => exact False.elim (hab h)
                | inr h => exact h
              rw [ihb hnd_bs hmem_bs]
              simp [hab]
        exact hcnt1 Flist (g x) hF_nodup hmem
      rw [hsum_congr Glist _ (fun _ => 1) hone]
      have hones : ∀ (L : List (Fin n → Fin n)), L.length = listSum L (fun _ => 1) := by
        intro L; induction L with
        | nil => rfl
        | cons _ tl ihtl => rw [hsum_cons, List.length_cons, ← ihtl]; omega
      exact hones Glist
    -- Each fiber {g ∈ Glist | g x = y} has the same size as stabCnt x (via right-multiplying by h0⁻¹ where h0 x = y)!
    have hfiber : ∀ y ∈ Flist, (Glist.filter (fun g => decide (g x = y))).length = stabCnt x := by
      intro y hy
      obtain ⟨h0, hh0_mem, hh0_xy⟩ := hTrans x hx y hy
      obtain ⟨h0i, hh0i_mem, hh0i_l, hh0i_r⟩ := hG_inv h0 hh0_mem
      -- Bijection between two Nodup lists A and B via f : α → α and g : α → α
      have hbij_len : ∀ (A B : List (Fin n → Fin n)) (φ ψ : (Fin n → Fin n) → (Fin n → Fin n)),
          A.Nodup → B.Nodup →
          (∀ a ∈ A, φ a ∈ B) → (∀ b ∈ B, ψ b ∈ A) →
          (∀ a ∈ A, ψ (φ a) = a) → (∀ b ∈ B, φ (ψ b) = b) →
          A.length = B.length := by
        intro A B φ ψ hA hB hAB hBA hψφ hφψ
        have hle : ∀ (X Y : List (Fin n → Fin n)) (f : (Fin n → Fin n) → (Fin n → Fin n)),
            X.Nodup → (∀ x ∈ X, f x ∈ Y) → (∀ x1 ∈ X, ∀ x2 ∈ X, f x1 = f x2 → x1 = x2) →
            X.length ≤ Y.length := by
          intro X Y f hX hfX hinj
          have hmap_nd : (X.map f).Nodup := by
            induction X with
            | nil => exact List.nodup_nil
            | cons a tl iht =>
              obtain ⟨ha, htl⟩ := List.nodup_cons.mp hX
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, iht htl (fun x hx => hfX x (List.mem_cons_of_mem a hx))
                (fun x1 hx1 x2 hx2 h => hinj x1 (List.mem_cons_of_mem a hx1) x2 (List.mem_cons_of_mem a hx2) h)⟩
              intro hmem; simp only [List.mem_map] at hmem
              obtain ⟨b, hb, hfb⟩ := hmem
              have heq := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
              exact ha (heq ▸ hb)
          have hsub : ∀ z ∈ X.map f, z ∈ Y := by
            intro z hz; simp only [List.mem_map] at hz; obtain ⟨a, ha, rfl⟩ := hz; exact hfX a ha
          have hcard : ∀ (P Q : List (Fin n → Fin n)), P.Nodup → (∀ z ∈ P, z ∈ Q) → P.length ≤ Q.length := by
            intro P; induction P with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons a tl ihP =>
              intro Q hndP hsubP
              letI : DecidableEq (Fin n → Fin n) := fun x y => Classical.propDecidable (x = y)
              have hmem : a ∈ Q := hsubP a (List.mem_cons_self ..)
              have hQ'_len : (Q.erase a).length + 1 = Q.length := by
                have := List.length_erase_of_mem hmem
                have hpos : 0 < Q.length := List.length_pos_of_mem hmem
                omega
              obtain ⟨ha, htl⟩ := List.nodup_cons.mp hndP
              have hsub_tl : ∀ z ∈ tl, z ∈ Q.erase a := by
                intro z hz; have hne : z ≠ a := fun h => ha (h ▸ hz)
                exact (List.mem_erase_of_ne hne).mpr (hsubP z (List.mem_cons_of_mem a hz))
              have := ihP (Q.erase a) htl hsub_tl
              simp only [List.length_cons]; omega
          have := hcard (X.map f) Y hmap_nd hsub
          rw [List.length_map] at this; exact this
        apply Nat.le_antisymm
        · exact hle A B φ hA hAB (fun a1 ha1 a2 ha2 h => by rw [← hψφ a1 ha1, ← hψφ a2 ha2, h])
        · exact hle B A ψ hB hBA (fun b1 hb1 b2 hb2 h => by rw [← hφψ b1 hb1, ← hφψ b2 hb2, h])
      apply hbij_len (Glist.filter (fun g => decide (g x = y))) (Glist.filter (fun g => decide (g x = x)))
        (fun g => comp g h0i) (fun g => comp g h0)
        (hG_nodup.filter _) (hG_nodup.filter _)
      · intro g hg
        simp only [List.mem_filter, decide_eq_true_eq] at hg ⊢
        refine ⟨hG_mul g hg.1 h0i hh0i_mem, ?_⟩
        show h0i (g x) = x
        rw [hg.2, ← hh0_xy]
        have hcomp_eq : h0i (h0 x) = e x := congrFun hh0i_l x
        rw [hcomp_eq, he_fix x hx]
      · intro g hg
        simp only [List.mem_filter, decide_eq_true_eq] at hg ⊢
        refine ⟨hG_mul g hg.1 h0 hh0_mem, ?_⟩
        show h0 (g x) = y
        rw [hg.2, hh0_xy]
      · intro g hg
        simp only [List.mem_filter] at hg
        change comp g (comp h0i h0) = g
        rw [hh0i_r, hG_id g hg.1]
      · intro g hg
        simp only [List.mem_filter] at hg
        change comp g (comp h0 h0i) = g
        rw [hh0i_l, hG_id g hg.1]
    rw [hpart, hsum_congr Flist _ (fun _ => stabCnt x) hfiber]
    have hconst : ∀ (L : List (Fin n)) (c : Nat), listSum L (fun _ => c) = L.length * c := by
      intro L c; induction L with
      | nil => simp [listSum]
      | cons _ tl iht => rw [hsum_cons, List.length_cons, iht, Nat.succ_mul]; omega
    exact hconst Flist (stabCnt x)
  -- Now |Flist| * ∑_{g ∈ Glist} fixCnt g = |Flist| * ∑_{x ∈ Flist} stabCnt x = ∑_{x ∈ Flist} |Glist| = |Flist| * |Glist|!
  have hburnside : listSum Glist fixCnt = Glist.length := by
    have hmul_sum : ∀ (L : List (Fin n)) (c : Nat) (f : Fin n → Nat),
        c * listSum L f = listSum L (fun x => c * f x) := by
      intro L c f; induction L with
      | nil => simp [listSum]
      | cons a tl iht => rw [hsum_cons, hsum_cons, Nat.mul_add, iht]
    have hconst : ∀ (L : List (Fin n)) (c : Nat), listSum L (fun _ => c) = L.length * c := by
      intro L c; induction L with
      | nil => simp [listSum]
      | cons _ tl iht => rw [hsum_cons, List.length_cons, iht, Nat.succ_mul]; omega
    have heq : Flist.length * listSum Glist fixCnt = Flist.length * Glist.length := by
      rw [hdouble, hmul_sum, hsum_congr Flist _ (fun _ => Glist.length) (fun x hx => (horbit_stab x hx).symm), hconst]
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  -- Since e ∈ Glist has fixCnt e = Flist.length ≥ 2, not all g ∈ Glist can have fixCnt g ≥ 1!
  have hfix_e : fixCnt e = Flist.length := by
    dsimp [fixCnt]
    have hfilt_all : ∀ (L : List (Fin n)), (∀ x ∈ L, e x = x) → L.filter (fun x => decide (e x = x)) = L := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons a tl iht =>
        intro h; rw [List.filter_cons]
        have ha : e a = a := h a (List.mem_cons_self ..)
        simp [ha, iht (fun x hx => h x (List.mem_cons_of_mem a hx))]
    rw [hfilt_all Flist he_fix]
  apply Classical.byContradiction
  intro hno
  have hall_ge1 : ∀ g ∈ Glist, 1 ≤ fixCnt g := by
    intro g hg
    have hex : ∃ x ∈ Flist, g x = x := by
      apply Classical.byContradiction; intro hno_x
      apply hno; refine ⟨g, hg, fun x hx heq => hno_x ⟨x, hx, heq⟩⟩
    obtain ⟨x, hxF, hgx⟩ := hex
    have hmem_filt : x ∈ Flist.filter (fun y => decide (g y = y)) :=
      List.mem_filter.mpr ⟨hxF, decide_eq_true hgx⟩
    exact List.length_pos_of_mem hmem_filt
  -- Show listSum Glist fixCnt ≥ Glist.length + (fixCnt e - 1) > Glist.length!
  have hgt : Glist.length < listSum Glist fixCnt := by
    have hsum_gt : ∀ (L : List (Fin n → Fin n)), e ∈ L → (∀ g ∈ L, 1 ≤ fixCnt g) →
        L.length < listSum L fixCnt := by
      intro L; induction L with
      | nil => intro h; exact False.elim (List.not_mem_nil h)
      | cons a tl iht =>
        intro heL hge1
        rw [hsum_cons, List.length_cons]
        have htl_ge : tl.length ≤ listSum tl fixCnt := by
          have hgen : ∀ (M : List (Fin n → Fin n)), (∀ g ∈ M, 1 ≤ fixCnt g) → M.length ≤ listSum M fixCnt := by
            intro M; induction M with
            | nil => intro _; exact Nat.le_refl 0
            | cons b bs ihb =>
              intro hb; rw [hsum_cons, List.length_cons]
              have h1 := hb b (List.mem_cons_self ..)
              have h2 := ihb (fun g hg => hb g (List.mem_cons_of_mem b hg))
              omega
          exact hgen tl (fun g hg => hge1 g (List.mem_cons_of_mem a hg))
        by_cases hae : a = e
        · subst hae; rw [hfix_e]; omega
        · have hetl : e ∈ tl := by
            simp only [List.mem_cons] at heL
            cases heL with
            | inl h => exact False.elim (hae h.symm)
            | inr h => exact h
          have h1 := hge1 a (List.mem_cons_self ..)
          have h2 := iht hetl (fun g hg => hge1 g (List.mem_cons_of_mem a hg))
          omega
    exact hsum_gt Glist he_mem hall_ge1
  omega

end DFA

end AutomataAndCore

/-! ## Section 6: Synchronized Algebra & Main Theorems -/

section SyncAlgebraAndMain

open DFA

variable {K : Type} [Field0 K]

private theorem finSum_succ' {R : Type u} [CRing R] {m : Nat} (f : Fin (m + 1) → R) :
    CRing.finSum f = CRing.add (CRing.finSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m)) := rfl

private theorem finSum_neg' {R : Type u} [CRing R] {m : Nat} (f : Fin m → R) :
    CRing.finSum (fun i => CRing.neg (f i)) = CRing.neg (CRing.finSum f) := by
  rw [← CRing.neg_one_mul, CRing.finSum_mul_left]
  exact CRing.finSum_congr (fun i => (CRing.neg_one_mul (f i)).symm)

private theorem mat_add_zero {R : Type u} [CRing R] {m : Nat} (A : Mat R m) :
    Mat.add A (Mat.zero m) = A := Mat.ext fun _ _ => CRing.add_zero _

private theorem mat_zero_add {R : Type u} [CRing R] {m : Nat} (A : Mat R m) :
    Mat.add (Mat.zero m) A = A := Mat.ext fun _ _ => CRing.zero_add _

private theorem mat_add_assoc {R : Type u} [CRing R] {m : Nat} (A B C : Mat R m) :
    Mat.add (Mat.add A B) C = Mat.add A (Mat.add B C) := Mat.ext fun _ _ => CRing.add_assoc _ _ _

private theorem mat_scale_zero {R : Type u} [CRing R] {m : Nat} (c : R) :
    Mat.scale c (Mat.zero m) = Mat.zero m := Mat.ext fun _ _ => CRing.mul_zero c

private theorem mat_scale_add {R : Type u} [CRing R] {m : Nat} (c : R) (A B : Mat R m) :
    Mat.scale c (Mat.add A B) = Mat.add (Mat.scale c A) (Mat.scale c B) :=
  Mat.ext fun _ _ => CRing.left_distrib _ _ _

private theorem mat_scale_scale {R : Type u} [CRing R] {m : Nat} (a b : R) (A : Mat R m) :
    Mat.scale a (Mat.scale b A) = Mat.scale (CRing.mul a b) A :=
  Mat.ext fun _ _ => (CRing.mul_assoc _ _ _).symm

private theorem mat_one_scale {R : Type u} [CRing R] {m : Nat} (A : Mat R m) :
    Mat.scale CRing.one A = A := Mat.ext fun _ _ => CRing.one_mul _

/-- Entry formula for `Mat.kronId A k` when `0 < d`. -/
theorem kronId_entry {R : Type u} [CRing R] {d : Nat} (hd : 0 < d) (A : Mat R d) (k : Nat)
    (i j : Fin (k * d)) :
    Mat.kronId A k i j =
      if i.val / d = j.val / d then A ⟨i.val % d, Nat.mod_lt _ hd⟩ ⟨j.val % d, Nat.mod_lt _ hd⟩
      else CRing.zero := by
  induction k with
  | zero =>
    have h := i.isLt; simp only [Nat.zero_mul] at h; exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    simp only [Mat.kronId, Mat.blockDiag]
    by_cases hi : i.val < k * d
    · by_cases hj : j.val < k * d
      · simp only [hi, hj, dite_true]
        exact ih ⟨i.val, hi⟩ ⟨j.val, hj⟩
      · simp only [hi, hj, dite_true, dite_false]
        have hdi : i.val / d < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hi (Nat.mul_comm k d))
        have hdj : k ≤ j.val / d := by
          have := Nat.div_le_div_right (c := d) (Nat.le_of_not_lt hj)
          rw [Nat.mul_div_cancel k hd] at this; exact this
        have hne : i.val / d ≠ j.val / d := by omega
        simp only [hne, ite_false]
    · by_cases hj : j.val < k * d
      · simp only [hi, hj, dite_false, dite_true]
        have hdj : j.val / d < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (Nat.mul_comm k d))
        have hdi : k ≤ i.val / d := by
          have := Nat.div_le_div_right (c := d) (Nat.le_of_not_lt hi)
          rw [Nat.mul_div_cancel k hd] at this; exact this
        have hne : i.val / d ≠ j.val / d := by omega
        simp only [hne, ite_false]
      · simp only [hi, hj, dite_false]
        have hi_lt : i.val < k * d + d := Nat.lt_of_lt_of_eq i.isLt (Nat.succ_mul k d)
        have hj_lt : j.val < k * d + d := Nat.lt_of_lt_of_eq j.isLt (Nat.succ_mul k d)
        have hi_ge : k * d ≤ i.val := Nat.le_of_not_lt hi
        have hj_ge : k * d ≤ j.val := Nat.le_of_not_lt hj
        have hdi : i.val / d = k := by
          have h1 : k ≤ i.val / d := by
            have := Nat.div_le_div_right (c := d) hi_ge
            rw [Nat.mul_div_cancel k hd] at this; exact this
          have h2 : i.val / d < k + 1 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm (k + 1) d))
          omega
        have hdj : j.val / d = k := by
          have h1 : k ≤ j.val / d := by
            have := Nat.div_le_div_right (c := d) hj_ge
            rw [Nat.mul_div_cancel k hd] at this; exact this
          have h2 : j.val / d < k + 1 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm (k + 1) d))
          omega
        have him : i.val % d = i.val - k * d := by
          have hdm := Nat.div_add_mod i.val d
          rw [hdi, Nat.mul_comm] at hdm; omega
        have hjm : j.val % d = j.val - k * d := by
          have hdm := Nat.div_add_mod j.val d
          rw [hdj, Nat.mul_comm] at hdm; omega
        simp only [hdi, hdj, ite_true]
        congr 1
        · exact Fin.ext him.symm
        · exact Fin.ext hjm.symm

theorem kronId_block_idx_lt {k d : Nat} (b : Fin k) (i : Fin d) : b.val * d + i.val < k * d := by
  have h1 : (b.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d b.isLt
  rw [Nat.succ_mul] at h1
  have := i.isLt; omega

theorem kronId_block_eval {R : Type u} [CRing R] {k d : Nat} (hd : 0 < d) (A : Mat R d)
    (b1 b2 : Fin k) (i j : Fin d) :
    Mat.kronId A k ⟨b1.val * d + i.val, kronId_block_idx_lt b1 i⟩
                   ⟨b2.val * d + j.val, kronId_block_idx_lt b2 j⟩ =
      if b1 = b2 then A i j else CRing.zero := by
  rw [kronId_entry hd]
  have hd1 : (b1.val * d + i.val) / d = b1.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have hd2 : (b2.val * d + j.val) / d = b2.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hm1 : (b1.val * d + i.val) % d = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hm2 : (b2.val * d + j.val) % d = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [hd1, hd2]
  by_cases h : b1 = b2
  · subst h; simp only [ite_true]
    congr 1
    · exact Fin.ext hm1
    · exact Fin.ext hm2
  · have hne : b1.val ≠ b2.val := fun heq => h (Fin.ext heq)
    simp only [h, hne, ite_false]

theorem finSum_block_split {R : Type u} [CRing R] (k d : Nat) (f : Fin (k * d) → R) :
    CRing.finSum f =
      CRing.finSum (fun b : Fin k => CRing.finSum (fun i : Fin d =>
        f ⟨b.val * d + i.val, kronId_block_idx_lt b i⟩)) := by
  induction k with
  | zero =>
    have hcast : ∀ {m1 m2 : Nat} (h : m1 = m2) (g : Fin m1 → R),
        CRing.finSum g = CRing.finSum (fun i : Fin m2 => g ⟨i.val, h ▸ i.isLt⟩) := by
      intro m1 m2 h g; subst h; rfl
    rw [hcast (Nat.zero_mul d) f]; rfl
  | succ k ih =>
    have hsplit : CRing.finSum f =
        CRing.add
          (CRing.finSum (fun x : Fin (k * d) =>
            f ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.mul_le_mul_right d (Nat.le_succ k))⟩))
          (CRing.finSum (fun i : Fin d =>
            f ⟨k * d + i.val, kronId_block_idx_lt (Fin.last k) i⟩)) := by
      have hcast : ∀ {m1 m2 : Nat} (h : m1 = m2) (g : Fin m1 → R),
          CRing.finSum g = CRing.finSum (fun i : Fin m2 => g ⟨i.val, h ▸ i.isLt⟩) := by
        intro m1 m2 h g; subst h; rfl
      rw [hcast (Nat.succ_mul k d) f, CRing.finSum_add_split]
    rw [hsplit, ih, finSum_succ']
    rfl

theorem kronId_mul {R : Type u} [CRing R] {d : Nat} (hd : 0 < d) (A B : Mat R d) (k : Nat) :
    Mat.mul (Mat.kronId A k) (Mat.kronId B k) = Mat.kronId (Mat.mul A B) k := by
  have hblock : ∀ (bi bj : Fin k) (ii jj : Fin d),
      Mat.mul (Mat.kronId A k) (Mat.kronId B k)
        ⟨bi.val * d + ii.val, kronId_block_idx_lt bi ii⟩
        ⟨bj.val * d + jj.val, kronId_block_idx_lt bj jj⟩ =
      Mat.kronId (Mat.mul A B) k
        ⟨bi.val * d + ii.val, kronId_block_idx_lt bi ii⟩
        ⟨bj.val * d + jj.val, kronId_block_idx_lt bj jj⟩ := by
    intro bi bj ii jj
    simp only [Mat.mul]
    rw [finSum_block_split k d, kronId_block_eval hd]
    have hterm : ∀ b : Fin k,
        CRing.finSum (fun t : Fin d =>
          CRing.mul (Mat.kronId A k ⟨bi.val * d + ii.val, kronId_block_idx_lt bi ii⟩
                                    ⟨b.val * d + t.val, kronId_block_idx_lt b t⟩)
                    (Mat.kronId B k ⟨b.val * d + t.val, kronId_block_idx_lt b t⟩
                                    ⟨bj.val * d + jj.val, kronId_block_idx_lt bj jj⟩)) =
        if b = bi then (if bi = bj then Mat.mul A B ii jj else CRing.zero) else CRing.zero := by
      intro b
      by_cases h1 : b = bi
      · subst h1
        simp only [ite_true]
        by_cases h2 : b = bj
        · subst h2
          simp only [ite_true, Mat.mul]
          apply CRing.finSum_congr; intro t
          rw [kronId_block_eval hd, kronId_block_eval hd]
          simp only [ite_true]
        · simp only [h2, ite_false]
          exact (CRing.finSum_congr fun t => by
            rw [kronId_block_eval hd, kronId_block_eval hd]
            simp only [ite_true, h2, ite_false, CRing.mul_zero]).trans CRing.finSum_zero
      · have hne : bi ≠ b := fun h => h1 h.symm
        simp only [h1, ite_false]
        exact (CRing.finSum_congr fun t => by
          rw [kronId_block_eval hd]
          simp only [hne, ite_false, CRing.zero_mul]).trans CRing.finSum_zero
    rw [CRing.finSum_congr hterm, CRing.finSum_single]
  apply Mat.ext; intro i j
  let bi : Fin k := ⟨i.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm k d))⟩
  let bj : Fin k := ⟨j.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm k d))⟩
  let ii : Fin d := ⟨i.val % d, Nat.mod_lt _ hd⟩
  let jj : Fin d := ⟨j.val % d, Nat.mod_lt _ hd⟩
  have hi_eq : i = ⟨bi.val * d + ii.val, kronId_block_idx_lt bi ii⟩ :=
    Fin.ext (by change i.val = i.val / d * d + i.val % d; rw [Nat.mul_comm (i.val / d) d]; exact (Nat.div_add_mod i.val d).symm)
  have hj_eq : j = ⟨bj.val * d + jj.val, kronId_block_idx_lt bj jj⟩ :=
    Fin.ext (by change j.val = j.val / d * d + j.val % d; rw [Nat.mul_comm (j.val / d) d]; exact (Nat.div_add_mod j.val d).symm)
  have h := hblock bi bj ii jj
  rw [← hi_eq, ← hj_eq] at h
  exact h

theorem kronId_id {R : Type u} [CRing R] {d : Nat} (hd : 0 < d) (k : Nat) :
    Mat.kronId (Mat.id (R := R) d) k = Mat.id (k * d) := by
  apply Mat.ext; intro i j
  rw [kronId_entry hd]
  simp only [Mat.id]
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
  · simp only [hij, ite_false]
    by_cases hdq : i.val / d = j.val / d
    · simp only [hdq, ite_true]
      have hmod_ne : i.val % d ≠ j.val % d := by
        intro hm; apply hij; apply Fin.ext
        have h1 := Nat.div_add_mod i.val d
        have h2 := Nat.div_add_mod j.val d
        rw [hdq, hm] at h1; exact h1.symm.trans h2
      have hfin_ne : (⟨i.val % d, Nat.mod_lt _ hd⟩ : Fin d) ≠ ⟨j.val % d, Nat.mod_lt _ hd⟩ :=
        fun h => hmod_ne (congrArg Fin.val h)
      simp only [hfin_ne, ite_false]
    · simp only [hdq, ite_false]

theorem kronId_zero {R : Type u} [CRing R] {d : Nat} (hd : 0 < d) (k : Nat) :
    Mat.kronId (Mat.zero (R := R) d) k = Mat.zero (k * d) := by
  apply Mat.ext; intro i j
  rw [kronId_entry hd]; simp only [Mat.zero]; split <;> rfl

theorem kronId_inj {R : Type u} [CRing R] {d k : Nat} (hd : 0 < d) (hk : 0 < k)
    (A B : Mat R d) (h : Mat.kronId A k = Mat.kronId B k) : A = B := by
  apply Mat.ext; intro i j
  let b0 : Fin k := ⟨0, hk⟩
  have h1 := congrFun (congrFun h ⟨b0.val * d + i.val, kronId_block_idx_lt b0 i⟩)
                                  ⟨b0.val * d + j.val, kronId_block_idx_lt b0 j⟩
  rw [kronId_block_eval hd, kronId_block_eval hd] at h1
  simp only [ite_true] at h1
  exact h1

/-- Row-vector times matrix multiplication: `(v * M) j = ∑_i v i * M i j`. -/
def rowVecMul {R : Type u} [CRing R] {m : Nat} (v : Fin m → R) (M : Mat R m) : Fin m → R :=
  fun j => CRing.finSum (fun i => CRing.mul (v i) (M i j))

theorem rowVecMul_assoc {R : Type u} [CRing R] {m : Nat} (v : Fin m → R) (A B : Mat R m) :
    rowVecMul (rowVecMul v A) B = rowVecMul v (Mat.mul A B) := by
  funext l; simp only [rowVecMul, Mat.mul]
  have h1 : ∀ j, CRing.mul (CRing.finSum fun i => CRing.mul (v i) (A i j)) (B j l) =
      CRing.finSum fun i => CRing.mul (v i) (CRing.mul (A i j) (B j l)) := by
    intro j; rw [CRing.finSum_mul_right]
    exact CRing.finSum_congr (fun i => CRing.mul_assoc _ _ _)
  rw [CRing.finSum_congr h1, CRing.finSum_comm]
  exact CRing.finSum_congr (fun i => (CRing.finSum_mul_left (v i) _).symm)

theorem rowVecMul_id {R : Type u} [CRing R] {m : Nat} (v : Fin m → R) :
    rowVecMul v (Mat.id m) = v := by
  funext j; simp only [rowVecMul, Mat.id]
  have h : ∀ i : Fin m, CRing.mul (v i) (if i = j then CRing.one else CRing.zero) =
      if i = j then v j else CRing.zero := by
    intro i; by_cases hij : i = j
    · subst hij; simp only [ite_true, CRing.mul_one]
    · simp only [hij, ite_false, CRing.mul_zero]
  rw [CRing.finSum_congr h, CRing.finSum_single]

theorem rowVecMul_add_left {R : Type u} [CRing R] {m : Nat} (u v : Fin m → R) (M : Mat R m) :
    rowVecMul (fun i => CRing.add (u i) (v i)) M =
      fun j => CRing.add (rowVecMul u M j) (rowVecMul v M j) := by
  funext j; simp only [rowVecMul]
  rw [← CRing.finSum_add]
  exact CRing.finSum_congr (fun i => CRing.right_distrib _ _ _)

theorem rowVecMul_add_right {R : Type u} [CRing R] {m : Nat} (v : Fin m → R) (A B : Mat R m) :
    rowVecMul v (Mat.add A B) = fun j => CRing.add (rowVecMul v A j) (rowVecMul v B j) := by
  funext j; simp only [rowVecMul, Mat.add]
  rw [← CRing.finSum_add]
  exact CRing.finSum_congr (fun i => CRing.left_distrib _ _ _)

theorem rowVecMul_scale_left {R : Type u} [CRing R] {m : Nat} (c : R) (v : Fin m → R) (M : Mat R m) :
    rowVecMul (fun i => CRing.mul c (v i)) M = fun j => CRing.mul c (rowVecMul v M j) := by
  funext j; simp only [rowVecMul, CRing.finSum_mul_left]
  exact CRing.finSum_congr (fun i => CRing.mul_assoc _ _ _)

theorem rowVecMul_scale_right {R : Type u} [CRing R] {m : Nat} (c : R) (v : Fin m → R) (M : Mat R m) :
    rowVecMul v (Mat.scale c M) = fun j => CRing.mul c (rowVecMul v M j) := by
  funext j; simp only [rowVecMul, Mat.scale, CRing.finSum_mul_left]
  exact CRing.finSum_congr (fun i => by rw [← CRing.mul_assoc, CRing.mul_comm (v i) c, CRing.mul_assoc])

theorem rowVecMul_zero_left {R : Type u} [CRing R] {m : Nat} (M : Mat R m) :
    rowVecMul (fun _ => CRing.zero) M = fun _ => CRing.zero := by
  funext j; simp only [rowVecMul]
  exact (CRing.finSum_congr (fun i => CRing.zero_mul (M i j))).trans CRing.finSum_zero

theorem rowVecMul_kronId {R : Type u} [CRing R] {k d : Nat} (hd : 0 < d)
    (v : Fin (k * d) → R) (A : Mat R d) (b : Fin k) (j : Fin d) :
    rowVecMul v (Mat.kronId A k) ⟨b.val * d + j.val, kronId_block_idx_lt b j⟩ =
      CRing.finSum (fun i : Fin d =>
        CRing.mul (v ⟨b.val * d + i.val, kronId_block_idx_lt b i⟩) (A i j)) := by
  simp only [rowVecMul]
  rw [finSum_block_split k d]
  have hterm : ∀ b' : Fin k,
      CRing.finSum (fun i : Fin d =>
        CRing.mul (v ⟨b'.val * d + i.val, kronId_block_idx_lt b' i⟩)
                  (Mat.kronId A k ⟨b'.val * d + i.val, kronId_block_idx_lt b' i⟩
                                  ⟨b.val * d + j.val, kronId_block_idx_lt b j⟩)) =
      if b' = b then
        CRing.finSum (fun i : Fin d =>
          CRing.mul (v ⟨b.val * d + i.val, kronId_block_idx_lt b i⟩) (A i j))
      else CRing.zero := by
    intro b'
    by_cases hb : b' = b
    · subst hb; simp only [ite_true]
      apply CRing.finSum_congr; intro i
      rw [kronId_block_eval hd]; simp only [ite_true]
    · simp only [hb, ite_false]
      rw [← CRing.finSum_zero (n := d)]
      apply CRing.finSum_congr; intro i
      rw [kronId_block_eval hd]; simp only [hb, ite_false, CRing.mul_zero]
  rw [CRing.finSum_congr hterm, CRing.finSum_single]

/-- A square matrix over a field with linearly independent rows has a two-sided inverse. -/
theorem exists_inv_of_linIndep_rows {m : Nat} (T : Mat K m)
    (hT : LinIndep (fun i : Fin m => T i)) :
    ∃ S : Mat K m, Mat.mul S T = Mat.id m ∧ Mat.mul T S = Mat.id m := by
  have hleft : ∀ M : Mat K m, LinIndep (fun i : Fin m => M i) → ∃ L : Mat K m, Mat.mul L M = Mat.id m := by
    intro M hM
    -- For every v : Vec K m, v is a linear combination of the rows of M
    have hspan : ∀ v : Vec K m, ∃ c : Fin m → K,
        (fun j => CRing.finSum (fun i : Fin m => CRing.mul (c i) (M i j))) = v := by
      intro v
      let w : Fin (m + 1) → Vec K m := fun idx =>
        if h : idx.val < m then M ⟨idx.val, h⟩ else v
      have hnot_li : ¬ LinIndep w := by
        intro hli
        have hle := linIndep_le_dim (K := K) w hli
        omega
      have hex : ∃ coeff : Fin (m + 1) → K,
          (∀ j, vecLinComb coeff w j = CRing.zero) ∧ ∃ idx : Fin (m + 1), coeff idx ≠ CRing.zero := by
        apply Classical.byContradiction; intro hno
        apply hnot_li; intro coeff hcomb idx
        apply Classical.byContradiction; intro hnz
        exact hno ⟨coeff, hcomb, idx, hnz⟩
      obtain ⟨coeff, hcomb, idx0, hnz0⟩ := hex
      -- coeff (Fin.last m) must be nonzero, else M's rows are linearly dependent
      have hlast_nz : coeff (Fin.last m) ≠ CRing.zero := by
        intro hlast0
        have hcombM : ∀ j, vecLinComb (fun i : Fin m => coeff i.castSucc) (fun i => M i) j = CRing.zero := by
          intro j
          have hcj := hcomb j
          simp only [vecLinComb] at hcj ⊢
          rw [finSum_succ'] at hcj
          have hlast_term : CRing.mul (coeff (Fin.last m)) (w (Fin.last m) j) = CRing.zero := by
            rw [hlast0, CRing.zero_mul]
          rw [hlast_term, CRing.add_zero] at hcj
          have heq_sum : CRing.finSum (fun i : Fin m => CRing.mul (coeff i.castSucc) (M i j)) =
              CRing.finSum (fun i : Fin m => CRing.mul (coeff i.castSucc) (w i.castSucc j)) :=
            CRing.finSum_congr (fun i => by simp only [w, Fin.val_castSucc, i.isLt, dite_true])
          rw [heq_sum]; exact hcj
        have hall0 := hM (fun i : Fin m => coeff i.castSucc) hcombM
        by_cases hlt : idx0.val < m
        · have := hall0 ⟨idx0.val, hlt⟩
          have heq : (⟨idx0.val, hlt⟩ : Fin m).castSucc = idx0 := Fin.ext rfl
          rw [heq] at this; exact hnz0 this
        · have hlast_val : (Fin.last m).val = m := rfl
          have heq : idx0 = Fin.last m := Fin.ext (by have := idx0.isLt; omega)
          rw [heq] at hnz0; exact hnz0 hlast0
      let inv_last := Field0.inv (coeff (Fin.last m))
      let c : Fin m → K := fun i => CRing.neg (CRing.mul inv_last (coeff i.castSucc))
      refine ⟨c, ?_⟩
      funext j
      have hcj := hcomb j
      simp only [vecLinComb] at hcj
      rw [finSum_succ'] at hcj
      have hw_last : w (Fin.last m) j = v j := by
        simp only [w, Fin.val_last, Nat.lt_irrefl, dite_false]
      rw [hw_last] at hcj
      -- ∑_{i < m} coeff i * M i j + coeff last * v j = 0
      have hmul := congrArg (CRing.mul inv_last) hcj
      rw [CRing.mul_zero, CRing.left_distrib, ← CRing.mul_assoc,
          CRing.mul_comm inv_last (coeff (Fin.last m)), Field0.mul_inv_cancel _ hlast_nz, CRing.one_mul] at hmul
      have hneg := congrArg (fun x => CRing.add (CRing.neg (CRing.mul inv_last (CRing.finSum fun i : Fin m => CRing.mul (coeff i.castSucc) (w i.castSucc j)))) x) hmul
      rw [CRing.add_zero, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add] at hneg
      rw [hneg]
      rw [← CRing.neg_one_mul, ← CRing.mul_assoc, CRing.finSum_mul_left]
      apply CRing.finSum_congr; intro i
      simp only [w, Fin.val_castSucc, i.isLt, dite_true, c]
      rw [← CRing.mul_assoc, CRing.neg_one_mul, ← CRing.neg_mul]
    -- Choose row i of L to produce the i-th standard basis vector
    have hrows : ∀ i : Fin m, ∃ r : Fin m → K,
        (fun j => CRing.finSum (fun t : Fin m => CRing.mul (r t) (M t j))) =
          (fun j => if i = j then CRing.one else CRing.zero) :=
      fun i => hspan (fun j => if i = j then CRing.one else CRing.zero)
    let L : Mat K m := fun i => Classical.choose (hrows i)
    refine ⟨L, Mat.ext fun i j => ?_⟩
    exact congrFun (Classical.choose_spec (hrows i)) j
  obtain ⟨S, hST⟩ := hleft T hT
  -- Rows of S are also linearly independent since S * T = I
  have hS_li : LinIndep (fun i : Fin m => S i) := by
    intro c hcomb i
    have hcomb_fn : (fun j => CRing.finSum (fun t => CRing.mul (c t) (S t j))) = fun _ => CRing.zero :=
      funext hcomb
    have hmul : rowVecMul (fun j => CRing.finSum (fun t => CRing.mul (c t) (S t j))) T =
        rowVecMul (fun _ => CRing.zero) T := congrArg (fun v => rowVecMul v T) hcomb_fn
    have hlhs : rowVecMul (fun j => CRing.finSum (fun t => CRing.mul (c t) (S t j))) T = c := by
      have : (fun j => CRing.finSum (fun t => CRing.mul (c t) (S t j))) = rowVecMul c S := rfl
      rw [this, rowVecMul_assoc, hST, rowVecMul_id]
    have hrhs : rowVecMul (fun _ => CRing.zero) T = fun _ => CRing.zero := rowVecMul_zero_left T
    rw [hlhs, hrhs] at hmul
    exact congrFun hmul i
  obtain ⟨T', hT'S⟩ := hleft S hS_li
  have hT'_eq : T' = T := by
    calc T' = Mat.mul T' (Mat.id m) := (Mat.mul_id T').symm
         _ = Mat.mul T' (Mat.mul S T) := by rw [hST]
         _ = Mat.mul (Mat.mul T' S) T := (Mat.mul_assoc T' S T).symm
         _ = Mat.mul (Mat.id m) T := by rw [hT'S]
         _ = T := Mat.id_mul T
  rw [hT'_eq] at hT'S
  exact ⟨S, hST, hT'S⟩

/-- Difference vector `δ_x - δ_y` in `Aug_K(Fin (m + 1))` coordinates `(v_1, ..., v_m)`. -/
def diffVec (K : Type) [CRing K] {m : Nat} (x y : Fin (m + 1)) : Fin m → K :=
  fun j => CRing.sub (if x = j.succ then CRing.one else CRing.zero)
                     (if y = j.succ then CRing.one else CRing.zero)

/-- Matrix of `f : Fin (m + 1) → Fin (m + 1)` on `Aug_K(Fin (m + 1))` in basis `{δ_{i+1} - δ_0}`. -/
def augMat (K : Type) [CRing K] {m : Nat} (f : Fin (m + 1) → Fin (m + 1)) : Mat K m :=
  fun i j => diffVec K (f i.succ) (f ⟨0, Nat.zero_lt_succ m⟩) j

theorem sum_delta_mul_augMat {m : Nat} (x : Fin (m + 1)) (f : Fin (m + 1) → Fin (m + 1)) (j : Fin m) :
    CRing.finSum (fun i : Fin m =>
      CRing.mul (if x = i.succ then CRing.one else CRing.zero) (augMat K f i j)) =
      diffVec K (f x) (f ⟨0, Nat.zero_lt_succ m⟩) j := by
  by_cases hx0 : x.val = 0
  · have hx : x = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hx0
    subst hx
    have h0 : ∀ i : Fin m,
        CRing.mul (if (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = i.succ then CRing.one else CRing.zero)
                  (augMat K f i j) = CRing.zero := by
      intro i
      have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ i.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [hne, ite_false, CRing.zero_mul]
    rw [CRing.finSum_congr h0, CRing.finSum_zero]
    simp only [diffVec, CRing.sub, CRing.add_right_neg]
  · have hpos : 0 < x.val := Nat.pos_of_ne_zero hx0
    have hlt : x.val - 1 < m := by have := x.isLt; omega
    let i0 : Fin m := ⟨x.val - 1, hlt⟩
    have hx : x = i0.succ := Fin.ext (by simp [i0]; omega)
    rw [hx]
    have hterm : ∀ i : Fin m,
        CRing.mul (if i0.succ = i.succ then CRing.one else CRing.zero) (augMat K f i j) =
          if i = i0 then augMat K f i0 j else CRing.zero := by
      intro i
      by_cases hi : i = i0
      · subst hi; simp only [ite_true, CRing.one_mul]
      · have hne : i0.succ ≠ i.succ := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        simp only [hi, hne, ite_false, CRing.zero_mul]
    rw [CRing.finSum_congr hterm, CRing.finSum_single]
    rfl

theorem diffVec_mul_augMat {m : Nat} (x y : Fin (m + 1)) (f : Fin (m + 1) → Fin (m + 1)) :
    rowVecMul (diffVec K x y) (augMat K f) = diffVec K (f x) (f y) := by
  funext j
  simp only [rowVecMul, diffVec, CRing.sub]
  have h1 : ∀ i : Fin m,
      CRing.mul (CRing.add (if x = i.succ then CRing.one else CRing.zero)
                           (CRing.neg (if y = i.succ then CRing.one else CRing.zero)))
                (augMat K f i j) =
      CRing.add (CRing.mul (if x = i.succ then CRing.one else CRing.zero) (augMat K f i j))
                (CRing.neg (CRing.mul (if y = i.succ then CRing.one else CRing.zero) (augMat K f i j))) := by
    intro i; rw [CRing.right_distrib, CRing.neg_mul]
  rw [CRing.finSum_congr h1, CRing.finSum_add, finSum_neg',
      sum_delta_mul_augMat, sum_delta_mul_augMat]
  simp only [diffVec, CRing.sub]
  -- (a - c) + -(b - c) = a - b
  rw [CRing.neg_add, CRing.neg_neg]
  let a : K := if f x = j.succ then CRing.one else CRing.zero
  let b : K := if f y = j.succ then CRing.one else CRing.zero
  let c : K := if f ⟨0, Nat.zero_lt_succ m⟩ = j.succ then CRing.one else CRing.zero
  change CRing.add (CRing.add a (CRing.neg c)) (CRing.add (CRing.neg b) c) = CRing.add a (CRing.neg b)
  calc CRing.add (CRing.add a (CRing.neg c)) (CRing.add (CRing.neg b) c)
      = CRing.add (CRing.add a (CRing.neg b)) (CRing.add (CRing.neg c) c) := by
        rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg c), CRing.add_comm (CRing.neg c) (CRing.neg b),
            CRing.add_assoc (CRing.neg b), ← CRing.add_assoc]
    _ = CRing.add a (CRing.neg b) := by
        rw [CRing.add_comm (CRing.neg c) c, CRing.add_right_neg, CRing.add_zero]

theorem augMat_comp {m : Nat} (f g : Fin (m + 1) → Fin (m + 1)) :
    augMat K (comp f g) = Mat.mul (augMat K f) (augMat K g) := by
  apply Mat.ext; intro i j
  have h := congrFun (diffVec_mul_augMat (K := K) (f i.succ) (f ⟨0, Nat.zero_lt_succ m⟩) g) j
  exact h.symm

theorem augMat_id {m : Nat} : augMat K (idFun (m + 1)) = Mat.id m := by
  apply Mat.ext; intro i j
  simp only [augMat, diffVec, idFun, Mat.id, CRing.sub]
  have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ j.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [h0ne, ite_false, CRing.neg_zero, CRing.add_zero]
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
  · have hne : i.succ ≠ j.succ := fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    simp only [hij, hne, ite_false]

theorem diffVec_eq_zero_iff {m : Nat} (x y : Fin (m + 1)) :
    diffVec K x y = (fun _ => CRing.zero) ↔ x = y := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hne
    by_cases hx0 : x.val = 0
    · have hy0 : y.val ≠ 0 := fun hy => hne (Fin.ext (by omega))
      let j : Fin m := ⟨y.val - 1, by have := y.isLt; omega⟩
      have hy : y = j.succ := Fin.ext (by simp [j]; omega)
      have hxne : x ≠ j.succ := fun hxj => by
        have hv : x.val = j.val + 1 := congrArg Fin.val hxj
        omega
      have hj := congrFun h j
      simp only [diffVec, hy, hxne, ite_false, ite_true, CRing.sub, CRing.zero_add] at hj
      have h10 : (CRing.one : K) = CRing.zero := by
        have := congrArg CRing.neg hj; rw [CRing.neg_neg, CRing.neg_zero] at this; exact this
      exact Field0.one_ne_zero h10
    · let j : Fin m := ⟨x.val - 1, by have := x.isLt; omega⟩
      have hx : x = j.succ := Fin.ext (by simp [j]; omega)
      have hyne : y ≠ j.succ := fun hyj => hne (hx.trans hyj.symm)
      have hj := congrFun h j
      simp only [diffVec, hx, hyne, ite_true, ite_false, CRing.sub, CRing.neg_zero, CRing.add_zero] at hj
      exact Field0.one_ne_zero hj
  · intro h; subst h; funext j; simp only [diffVec, CRing.sub, CRing.add_right_neg]

theorem augMat_zero_iff_isReset {m : Nat} (f : Fin (m + 1) → Fin (m + 1)) :
    augMat K f = Mat.zero m ↔ IsReset f := by
  constructor
  · intro h x y
    have hall : ∀ q : Fin (m + 1), f q = f ⟨0, Nat.zero_lt_succ m⟩ := by
      intro q
      by_cases hq0 : q.val = 0
      · exact congrArg f (Fin.ext hq0)
      · let i : Fin m := ⟨q.val - 1, by have := q.isLt; omega⟩
        have hq : q = i.succ := Fin.ext (by simp [i]; omega)
        rw [hq]
        have hi : diffVec K (f i.succ) (f ⟨0, Nat.zero_lt_succ m⟩) = fun _ => CRing.zero :=
          funext fun j => congrFun (congrFun h i) j
        exact (diffVec_eq_zero_iff _ _).mp hi
    exact (hall x).trans (hall y).symm
  · intro hres
    apply Mat.ext; intro i j
    have heq : f i.succ = f ⟨0, Nat.zero_lt_succ m⟩ := hres _ _
    simp only [augMat, Mat.zero, heq, diffVec, CRing.sub, CRing.add_right_neg]

/-- Trace of an idempotent `augMat K e` equals `|Fix(e)| - 1`. -/
theorem augMat_trace_idem {m : Nat} (e : Fin (m + 1) → Fin (m + 1)) (he : comp e e = e) :
    let Flist := (allFin (m + 1)).filter (fun q => decide (e q = q))
    1 ≤ Flist.length ∧
    Mat.trace (augMat K e) = CRing.intCast ((Flist.length : Int) - 1) := by
  intro Flist
  have he_fix_img : e (e ⟨0, Nat.zero_lt_succ m⟩) = e ⟨0, Nat.zero_lt_succ m⟩ := congrFun he _
  have hmem0 : e ⟨0, Nat.zero_lt_succ m⟩ ∈ Flist :=
    List.mem_filter.mpr ⟨mem_allFin _, decide_eq_true he_fix_img⟩
  have hge1 : 1 ≤ Flist.length := List.length_pos_of_mem hmem0
  refine ⟨hge1, ?_⟩
  -- Relate `finSum (fun i : Fin m => if p i.succ then 1 else 0)` to filtered list length
  have hsum_count : ∀ (k : Nat) (p : Fin k → Bool),
      CRing.finSum (R := K) (fun i : Fin k => if p i then CRing.one else CRing.zero) =
        CRing.natCast ((allFin k).filter p).length := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro p
      rw [finSum_succ']
      simp only [allFin, List.filter_append, List.length_append, List.filter_map, List.length_map,
                 List.filter_cons, List.filter_nil]
      have hih := ih (fun i : Fin k => p i.castSucc)
      have hmap_eq : (allFin k).filter (p ∘ Fin.castSucc) = (allFin k).filter (fun i => p i.castSucc) := rfl
      rw [hmap_eq]
      cases hp : p (Fin.last k)
      · simp only [Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero, CRing.add_zero]
        exact hih
      · simp only [ite_true, List.length_cons, List.length_nil]
        rw [hih, CRing.natCast]
  -- Split `Flist` into `q = 0` and `q = i.succ`
  have hF_split : Flist.length =
      (if e ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
      ((allFin m).filter (fun i : Fin m => decide (e i.succ = i.succ))).length := by
    -- Bijection between `allFin (m + 1)` and `0 :: (allFin m).map Fin.succ`
    have hperm_len : ∀ (L1 L2 : List (Fin (m + 1))) (q : Fin (m + 1) → Bool),
        L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) →
        (L1.filter q).length = (L2.filter q).length := by
      intro L1 L2 q h1 h2 hiff
      have hle : ∀ (A B : List (Fin (m + 1))), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
        intro A; induction A with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a tl ihA =>
          intro B hndA hsubA
          have hmem : a ∈ B := hsubA a (List.mem_cons_self ..)
          have hB'_len : (B.erase a).length + 1 = B.length := by
            have := List.length_erase_of_mem hmem
            have := List.length_pos_of_mem hmem
            omega
          obtain ⟨ha, htl⟩ := List.nodup_cons.mp hndA
          have hsub_tl : ∀ x ∈ tl, x ∈ B.erase a := by
            intro x hx; have hne : x ≠ a := fun h => ha (h ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr (hsubA x (List.mem_cons_of_mem a hx))
          have := ihA (B.erase a) htl hsub_tl
          simp only [List.length_cons]; omega
      apply Nat.le_antisymm
      · exact hle _ _ (h1.filter _) (fun x hx => by
          simp only [List.mem_filter] at hx ⊢; exact ⟨(hiff x).mp hx.1, hx.2⟩)
      · exact hle _ _ (h2.filter _) (fun x hx => by
          simp only [List.mem_filter] at hx ⊢; exact ⟨(hiff x).mpr hx.1, hx.2⟩)
    let L2 : List (Fin (m + 1)) := ⟨0, Nat.zero_lt_succ m⟩ :: (allFin m).map Fin.succ
    have hL2_nd : L2.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, List.Pairwise.map Fin.succ (fun {a b} hne heq => hne (Fin.ext (by
        have := congrArg (fun x : Fin (m + 1) => x.val) heq; simp at this; omega))) (nodup_allFin m)⟩
      intro hmem; simp only [List.mem_map] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      have := congrArg Fin.val hi; simp at this
    have hiff : ∀ x : Fin (m + 1), x ∈ allFin (m + 1) ↔ x ∈ L2 := by
      intro x; constructor
      · intro _; simp only [L2, List.mem_cons, List.mem_map]
        by_cases hx0 : x.val = 0
        · exact Or.inl (Fin.ext hx0)
        · right; refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, mem_allFin _, Fin.ext (by simp; omega)⟩
      · intro _; exact mem_allFin x
    rw [hperm_len (allFin (m + 1)) L2 _ (nodup_allFin _) hL2_nd hiff]
    simp only [L2, List.filter_cons, List.filter_map, List.length_map]
    have hcomp_f : ((fun q => decide (e q = q)) ∘ Fin.succ) = (fun i : Fin m => decide (e i.succ = i.succ)) := rfl
    rw [hcomp_f]
    by_cases h0 : e ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ m⟩
    · simp only [h0, decide_true, ite_true, List.length_cons, List.length_map]
      exact Nat.add_comm _ 1
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false, Nat.zero_add, List.length_map]
  -- Now compute `Mat.trace (augMat K e)`
  simp only [Mat.trace, augMat, diffVec, CRing.sub]
  rw [CRing.finSum_add, finSum_neg']
  have hpos_sum : CRing.finSum (R := K) (fun i : Fin m => if e i.succ = i.succ then CRing.one else CRing.zero) =
      CRing.natCast ((allFin m).filter (fun i : Fin m => decide (e i.succ = i.succ))).length := by
    have h1 := hsum_count m (fun i : Fin m => decide (e i.succ = i.succ))
    rw [← h1]; apply CRing.finSum_congr; intro i
    by_cases h : e i.succ = i.succ <;> simp [h]
  have h0_sum : CRing.finSum (R := K) (fun i : Fin m => if e ⟨0, Nat.zero_lt_succ m⟩ = i.succ then CRing.one else CRing.zero) =
      if e ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ m⟩ then CRing.zero else CRing.one := by
    by_cases h0 : e ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ m⟩
    · simp only [h0, ite_true]
      exact (CRing.finSum_congr (fun i => by
        have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ i.succ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [hne, ite_false])).trans CRing.finSum_zero
    · simp only [h0, ite_false]
      have hpos : 0 < (e ⟨0, Nat.zero_lt_succ m⟩).val := Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv))
      let i0 : Fin m := ⟨(e ⟨0, Nat.zero_lt_succ m⟩).val - 1, by have := (e ⟨0, Nat.zero_lt_succ m⟩).isLt; omega⟩
      have he0 : e ⟨0, Nat.zero_lt_succ m⟩ = i0.succ := Fin.ext (by
        change (e ⟨0, Nat.zero_lt_succ m⟩).val = ((e ⟨0, Nat.zero_lt_succ m⟩).val - 1) + 1; omega)
      have hterm : ∀ i : Fin m, (if e ⟨0, Nat.zero_lt_succ m⟩ = i.succ then (CRing.one : K) else CRing.zero) =
          if i = i0 then CRing.one else CRing.zero := by
        intro i; rw [he0]
        by_cases hi : i = i0
        · subst hi; simp only [ite_true]
        · have hne : i0.succ ≠ i.succ := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          simp only [hi, hne, ite_false]
      rw [CRing.finSum_congr hterm, CRing.finSum_single]
  rw [hpos_sum, h0_sum]
  let P := ((allFin m).filter (fun i : Fin m => decide (e i.succ = i.succ))).length
  change CRing.add (CRing.natCast P) (CRing.neg _) = _
  by_cases h0 : e ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ m⟩
  · simp only [h0, ite_true, CRing.neg_zero, CRing.add_zero] at hF_split ⊢
    have hFl : (Flist.length : Int) - 1 = (P : Int) := by
      have : Flist.length = 1 + P := hF_split
      omega
    rw [hFl]; rfl
  · simp only [h0, ite_false, Nat.zero_add] at hF_split ⊢
    have hFl : (Flist.length : Int) - 1 = (P : Int) + (-1 : Int) := by
      have : Flist.length = P := hF_split
      omega
    rw [hFl, CRing.intCast_add]
    change CRing.add (CRing.natCast P) (CRing.neg CRing.one) =
      CRing.add (CRing.natCast P) (CRing.neg (CRing.add CRing.zero CRing.one))
    rw [CRing.zero_add]

/-- Exact faithful realization of simple synchronized algebra `R_K(A) ≃ M_d(K)` on `Aug_K(Q) ≃ (K^d)^k`. -/
structure HasSimpleSyncAlgebra (K : Type) [Field0 K] (d k : Nat) (A : DFA (k * d + 1)) where
  hd : 0 < d
  hk : 0 < k
  U : Mat K (k * d)
  V : Mat K (k * d)
  hUV : Mat.mul U V = Mat.id (k * d)
  hVU : Mat.mul V U = Mat.id (k * d)
  X : (Fin (k * d + 1) → Fin (k * d + 1)) → Mat K d
  hconj : ∀ f, A.InMonoid f → Mat.mul (Mat.mul U (augMat K f)) V = Mat.kronId (X f) k
  hspan : ∀ M : Mat K d, ∃ L : List (K × (Fin (k * d + 1) → Fin (k * d + 1))),
    (∀ p ∈ L, A.InMonoid p.2) ∧
    L.foldl (fun acc p => Mat.add acc (Mat.scale p.1 (X p.2))) (Mat.zero d) = M

/-- Helper: `Mat.foldl` linear combination over a list. -/
def matLinComb {R : Type u} [CRing R] {d : Nat} {α : Type}
    (L : List (R × α)) (F : α → Mat R d) : Mat R d :=
  L.foldl (fun acc p => Mat.add acc (Mat.scale p.1 (F p.2))) (Mat.zero d)

theorem matLinComb_cons {R : Type u} [CRing R] {d : Nat} {α : Type}
    (a : R × α) (tl : List (R × α)) (F : α → Mat R d) :
    matLinComb (a :: tl) F = Mat.add (Mat.scale a.1 (F a.2)) (matLinComb tl F) := by
  have hfold : ∀ (L : List (R × α)) (init : Mat R d),
      L.foldl (fun acc p => Mat.add acc (Mat.scale p.1 (F p.2))) init =
      Mat.add init (matLinComb L F) := by
    intro L; induction L with
    | nil => intro init; exact (mat_add_zero init).symm
    | cons b bs ih =>
      intro init
      simp only [matLinComb, List.foldl_cons]
      rw [ih, ih (Mat.add (Mat.zero d) (Mat.scale b.1 (F b.2))), mat_zero_add, mat_add_assoc]
  simp only [matLinComb, List.foldl_cons, mat_zero_add]
  exact hfold tl (Mat.scale a.1 (F a.2))

theorem matLinComb_append {R : Type u} [CRing R] {d : Nat} {α : Type}
    (L1 L2 : List (R × α)) (F : α → Mat R d) :
    matLinComb (L1 ++ L2) F = Mat.add (matLinComb L1 F) (matLinComb L2 F) := by
  induction L1 with
  | nil => exact (mat_zero_add _).symm
  | cons a tl ih =>
    simp only [List.cons_append, matLinComb_cons, ih, mat_add_assoc]

theorem matLinComb_mul_left {R : Type u} [CRing R] {d : Nat} {α : Type}
    (C : Mat R d) (L : List (R × α)) (F : α → Mat R d) :
    Mat.mul C (matLinComb L F) = matLinComb L (fun x => Mat.mul C (F x)) := by
  induction L with
  | nil => exact Mat.mul_zero C
  | cons a tl ih =>
    rw [matLinComb_cons, matLinComb_cons, Mat.mul_add, Mat.mul_scale, ih]

theorem matLinComb_mul_right {R : Type u} [CRing R] {d : Nat} {α : Type}
    (L : List (R × α)) (F : α → Mat R d) (C : Mat R d) :
    Mat.mul (matLinComb L F) C = matLinComb L (fun x => Mat.mul (F x) C) := by
  induction L with
  | nil => exact Mat.zero_mul C
  | cons a tl ih =>
    rw [matLinComb_cons, matLinComb_cons, Mat.add_mul, Mat.scale_mul, ih]

theorem matLinComb_scale {R : Type u} [CRing R] {d : Nat} {α : Type}
    (c : R) (L : List (R × α)) (F : α → Mat R d) :
    Mat.scale c (matLinComb L F) = matLinComb (L.map fun p => (CRing.mul c p.1, p.2)) F := by
  induction L with
  | nil => exact mat_scale_zero c
  | cons a tl ih =>
    simp only [List.map_cons, matLinComb_cons, mat_scale_add, mat_scale_scale, ih]

theorem matLinComb_congr {R : Type u} [CRing R] {d : Nat} {α : Type}
    (L : List (R × α)) (F G : α → Mat R d) (h : ∀ p ∈ L, F p.2 = G p.2) :
    matLinComb L F = matLinComb L G := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [matLinComb_cons, matLinComb_cons, h a (List.mem_cons_self ..),
        ih (fun p hp => h p (List.mem_cons_of_mem a hp))]

theorem HasSimpleSyncAlgebra.X_comp {d k : Nat} {A : DFA (k * d + 1)}
    (H : HasSimpleSyncAlgebra K d k A) {f g : Fin (k * d + 1) → Fin (k * d + 1)}
    (hf : A.InMonoid f) (hg : A.InMonoid g) :
    H.X (comp f g) = Mat.mul (H.X f) (H.X g) := by
  apply kronId_inj H.hd H.hk
  rw [← H.hconj _ (comp_inMonoid hf hg), ← kronId_mul H.hd, ← H.hconj f hf, ← H.hconj g hg]
  rw [augMat_comp]
  calc Mat.mul (Mat.mul H.U (Mat.mul (augMat K f) (augMat K g))) H.V
      = Mat.mul (Mat.mul H.U (Mat.mul (augMat K f) (Mat.mul (Mat.id (k * d)) (augMat K g)))) H.V := by
        rw [Mat.id_mul]
    _ = Mat.mul (Mat.mul H.U (Mat.mul (augMat K f) (Mat.mul (Mat.mul H.V H.U) (augMat K g)))) H.V := by
        rw [H.hVU]
    _ = Mat.mul (Mat.mul (Mat.mul H.U (augMat K f)) H.V) (Mat.mul (Mat.mul H.U (augMat K g)) H.V) := by
        simp only [Mat.mul_assoc]

theorem HasSimpleSyncAlgebra.X_zero_iff {d k : Nat} {A : DFA (k * d + 1)}
    (H : HasSimpleSyncAlgebra K d k A) {f : Fin (k * d + 1) → Fin (k * d + 1)}
    (hf : A.InMonoid f) :
    H.X f = Mat.zero d ↔ IsReset f := by
  rw [← augMat_zero_iff_isReset (K := K)]
  constructor
  · intro hX
    have h1 := H.hconj f hf
    rw [hX, kronId_zero H.hd] at h1
    have h2 : augMat K f = Mat.mul (Mat.mul H.V (Mat.zero (k * d))) H.U := by
      rw [← h1]
      calc augMat K f = Mat.mul (Mat.id _) (Mat.mul (augMat K f) (Mat.id _)) := by rw [Mat.mul_id, Mat.id_mul]
           _ = Mat.mul (Mat.mul H.V H.U) (Mat.mul (augMat K f) (Mat.mul H.V H.U)) := by rw [H.hVU]
           _ = Mat.mul (Mat.mul H.V (Mat.mul (Mat.mul H.U (augMat K f)) H.V)) H.U := by simp only [Mat.mul_assoc]
    rw [h2, Mat.mul_zero, Mat.zero_mul]
  · intro hM
    apply kronId_inj H.hd H.hk
    rw [← H.hconj f hf, hM, Mat.mul_zero, Mat.zero_mul, kronId_zero H.hd]

/-- If `A` is NOT simple and has simple synchronized algebra `M_d(K)` of multiplicity `k`, then `2 ≤ k`. -/
theorem k_ge_two_of_not_simple {d k : Nat} {A : DFA (k * d + 1)}
    (H : HasSimpleSyncAlgebra K d k A) (hns : ¬ A.IsSimpleDFA) : 2 ≤ k := by
  have hk1 := H.hk
  apply Classical.byContradiction; intro hk_lt
  have hk_eq : k = 1 := by omega
  -- Extract a nontrivial proper congruence `σ`
  have hex_sig : ∃ σ : Fin (k * d + 1) → Fin (k * d + 1) → Prop,
      A.IsCongruence σ ∧ ¬ IsTrivialCong σ ∧ ¬ IsUniversalCong σ := by
    apply Classical.byContradiction; intro hno
    apply hns; intro σ hcong
    by_cases ht : IsTrivialCong σ
    · exact Or.inl ht
    · by_cases hu : IsUniversalCong σ
      · exact Or.inr hu
      · exact False.elim (hno ⟨σ, hcong, ht, hu⟩)
  obtain ⟨σ, hσ, hσ_nt, hσ_nu⟩ := hex_sig
  have hex_xy : ∃ x0 y0, x0 ≠ y0 ∧ σ x0 y0 := by
    apply Classical.byContradiction; intro hno
    apply hσ_nt; intro p q; constructor
    · intro hpq; exact Classical.byContradiction (fun hne => hno ⟨p, q, hne, hpq⟩)
    · intro h; subst h; exact hσ.refl p
  have hex_pq : ∃ p0 q0, ¬ σ p0 q0 := by
    apply Classical.byContradiction; intro hno
    apply hσ_nu; intro p q; exact Classical.byContradiction (fun hnr => hno ⟨p, q, hnr⟩)
  obtain ⟨x0, y0, hxy_ne, hxy_rel⟩ := hex_xy
  obtain ⟨p0, q0, hpq_nrel⟩ := hex_pq
  -- Define linear functional `ℓ(v) = ∑_j v_j * (φ(j+1) - φ(0))` where `φ(z) = [σ z p0]`
  let φ : Fin (k * d + 1) → K := fun z => @ite _ (σ z p0) (Classical.propDecidable _) CRing.one CRing.zero
  let cvec : Fin (k * d) → K := fun j => CRing.sub (φ j.succ) (φ ⟨0, Nat.zero_lt_succ _⟩)
  let ell : (Fin (k * d) → K) → K := fun v => CRing.finSum (fun j => CRing.mul (v j) (cvec j))
  -- Compute `ell (diffVec K a b) = φ a - φ b`
  have hell_diff : ∀ a b : Fin (k * d + 1), ell (diffVec K a b) = CRing.sub (φ a) (φ b) := by
    have hdelta : ∀ z : Fin (k * d + 1),
        CRing.finSum (fun j : Fin (k * d) =>
          CRing.mul (if z = j.succ then CRing.one else CRing.zero) (cvec j)) =
          CRing.sub (φ z) (φ ⟨0, Nat.zero_lt_succ _⟩) := by
      intro z
      by_cases hz0 : z.val = 0
      · have hz : z = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hz0
        subst hz
        have h0 : ∀ j : Fin (k * d),
            CRing.mul (if (⟨0, Nat.zero_lt_succ _⟩ : Fin (k * d + 1)) = j.succ then CRing.one else CRing.zero)
                      (cvec j) = CRing.zero := by
          intro j; have hne : (⟨0, Nat.zero_lt_succ _⟩ : Fin (k * d + 1)) ≠ j.succ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp only [hne, ite_false, CRing.zero_mul]
        rw [CRing.finSum_congr h0, CRing.finSum_zero]
        simp only [CRing.sub, CRing.add_right_neg]
      · let j0 : Fin (k * d) := ⟨z.val - 1, by have := z.isLt; omega⟩
        have hz : z = j0.succ := Fin.ext (by simp [j0]; omega)
        rw [hz]
        have hterm : ∀ j : Fin (k * d),
            CRing.mul (if j0.succ = j.succ then CRing.one else CRing.zero) (cvec j) =
              if j = j0 then cvec j0 else CRing.zero := by
          intro j; by_cases hj : j = j0
          · subst hj; simp only [ite_true, CRing.one_mul]
          · have hne : j0.succ ≠ j.succ := fun h => hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            simp only [hj, hne, ite_false, CRing.zero_mul]
        rw [CRing.finSum_congr hterm, CRing.finSum_single]
    intro a b
    simp only [ell, diffVec, CRing.sub]
    have h1 : ∀ j : Fin (k * d),
        CRing.mul (CRing.add (if a = j.succ then CRing.one else CRing.zero)
                             (CRing.neg (if b = j.succ then CRing.one else CRing.zero))) (cvec j) =
        CRing.add (CRing.mul (if a = j.succ then CRing.one else CRing.zero) (cvec j))
                  (CRing.neg (CRing.mul (if b = j.succ then CRing.one else CRing.zero) (cvec j))) := by
      intro j; rw [CRing.right_distrib, CRing.neg_mul]
    rw [CRing.finSum_congr h1, CRing.finSum_add, finSum_neg', hdelta a, hdelta b]
    simp only [CRing.sub, CRing.neg_add, CRing.neg_neg]
    calc CRing.add (CRing.add (φ a) (CRing.neg (φ ⟨0, _⟩))) (CRing.add (CRing.neg (φ b)) (φ ⟨0, _⟩))
        = CRing.add (CRing.add (φ a) (CRing.neg (φ b))) (CRing.add (CRing.neg (φ ⟨0, _⟩)) (φ ⟨0, _⟩)) := by
          rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg (φ ⟨0, _⟩)),
              CRing.add_comm (CRing.neg (φ ⟨0, _⟩)) (CRing.neg (φ b)),
              CRing.add_assoc (CRing.neg (φ b)), ← CRing.add_assoc]
      _ = CRing.add (φ a) (CRing.neg (φ b)) := by
          rw [CRing.add_comm (CRing.neg (φ ⟨0, _⟩)), CRing.add_right_neg, CRing.add_zero]
  -- `cvec ≠ 0` since `ell (diffVec K p0 q0) = 1 ≠ 0`
  have hcvec_nz : ∃ j0 : Fin (k * d), cvec j0 ≠ CRing.zero := by
    apply Classical.byContradiction; intro hno
    have hall0 : ∀ j, cvec j = CRing.zero := fun j => Classical.byContradiction (fun h => hno ⟨j, h⟩)
    have h0 : ell (diffVec K p0 q0) = CRing.zero := by
      simp only [ell]
      exact (CRing.finSum_congr (fun j => by rw [hall0 j, CRing.mul_zero])).trans CRing.finSum_zero
    rw [hell_diff] at h0
    have hp0 : φ p0 = CRing.one := by simp only [φ, hσ.refl p0, ite_true]
    have hq0 : φ q0 = CRing.zero := by
      have hnq : ¬ σ q0 p0 := fun h => hpq_nrel (hσ.symm h)
      simp only [φ, hnq, ite_false]
    rw [hp0, hq0] at h0
    simp only [CRing.sub, CRing.neg_zero, CRing.add_zero] at h0
    exact Field0.one_ne_zero h0
  obtain ⟨j0, hj0⟩ := hcvec_nz
  -- `w := diffVec K x0 y0 ≠ 0`
  let w := diffVec K x0 y0
  have hw_nz : ∃ i0 : Fin (k * d), w i0 ≠ CRing.zero := by
    apply Classical.byContradiction; intro hno
    have hall0 : w = fun _ => CRing.zero := funext fun i => Classical.byContradiction (fun h => hno ⟨i, h⟩)
    exact hxy_ne ((diffVec_eq_zero_iff x0 y0).mp hall0)
  obtain ⟨i0, hi0⟩ := hw_nz
  -- For every `f ∈ M(A)`, `ell (rowVecMul w (augMat K f)) = 0`
  have hell_f : ∀ f, A.InMonoid f → ell (rowVecMul w (augMat K f)) = CRing.zero := by
    intro f hf
    rw [diffVec_mul_augMat, hell_diff]
    have hrel : σ (f x0) (f y0) := hσ.compat_monoid hf hxy_rel
    have hφ : φ (f x0) = φ (f y0) := by
      simp only [φ]
      by_cases h1 : σ (f x0) p0
      · have h2 : σ (f y0) p0 := hσ.trans (hσ.symm hrel) h1
        simp only [h1, h2, ite_true]
      · have h2 : ¬ σ (f y0) p0 := fun h => h1 (hσ.trans hrel h)
        simp only [h1, h2, ite_false]
    rw [hφ]; simp only [CRing.sub, CRing.add_right_neg]
  -- Since `k = 1`, `{augMat K f | f ∈ M(A)}` spans ALL of `Mat K (k * d)`!
  -- Specifically, take `M0 := Mat.unit (k * d) i0 j0` and conjugate `H.U * M0 * H.V` into `Mat K d`.
  let M0 : Mat K (k * d) := Mat.unit (k * d) i0 j0
  let C : Mat K (k * d) := Mat.mul (Mat.mul H.U M0) H.V
  let Cd : Mat K d := fun a b => C ⟨a.val, by rw [hk_eq, Nat.one_mul]; exact a.isLt⟩
                                   ⟨b.val, by rw [hk_eq, Nat.one_mul]; exact b.isLt⟩
  obtain ⟨L, hL_mon, hL_eq⟩ := H.hspan Cd
  -- `Mat.kronId Cd k = C` since `k = 1`!
  have hkron_C : Mat.kronId Cd k = C := by
    apply Mat.ext; intro a b
    rw [kronId_entry H.hd]
    have ha : a.val < d := Nat.lt_of_lt_of_eq a.isLt (by rw [hk_eq, Nat.one_mul])
    have hb : b.val < d := Nat.lt_of_lt_of_eq b.isLt (by rw [hk_eq, Nat.one_mul])
    have hda : a.val / d = 0 := Nat.div_eq_of_lt ha
    have hdb : b.val / d = 0 := Nat.div_eq_of_lt hb
    have hma : a.val % d = a.val := Nat.mod_eq_of_lt ha
    have hmb : b.val % d = b.val := Nat.mod_eq_of_lt hb
    simp only [hda, hdb, ite_true, Cd]
    congr 1
    · exact Fin.ext hma
    · exact Fin.ext hmb
  -- Hence `M0 = matLinComb L (augMat K)`!
  have hM0_comb : M0 = matLinComb L (fun f => augMat K f) := by
    have hkron_lin : ∀ (Ls : List (K × (Fin (k * d + 1) → Fin (k * d + 1)))),
        (∀ p ∈ Ls, A.InMonoid p.2) →
        Mat.kronId (matLinComb Ls H.X) k =
          Mat.mul (Mat.mul H.U (matLinComb Ls (fun f => augMat K f))) H.V := by
      intro Ls; induction Ls with
      | nil => intro _; simp only [matLinComb, List.foldl_nil, Mat.mul_zero, Mat.zero_mul, kronId_zero H.hd]
      | cons p tl ih =>
        intro hmem
        rw [matLinComb_cons, matLinComb_cons]
        have hkron_add : ∀ A1 A2 : Mat K d,
            Mat.kronId (Mat.add A1 A2) k = Mat.add (Mat.kronId A1 k) (Mat.kronId A2 k) := by
          intro A1 A2; apply Mat.ext; intro a b
          rw [kronId_entry H.hd]; simp only [Mat.add]; rw [kronId_entry H.hd, kronId_entry H.hd]
          split <;> simp [CRing.add_zero]
        have hkron_scale : ∀ (c : K) (A1 : Mat K d),
            Mat.kronId (Mat.scale c A1) k = Mat.scale c (Mat.kronId A1 k) := by
          intro c A1; apply Mat.ext; intro a b
          rw [kronId_entry H.hd]; simp only [Mat.scale]; rw [kronId_entry H.hd]
          split <;> simp [CRing.mul_zero]
        rw [hkron_add, hkron_scale, ih (fun q hq => hmem q (List.mem_cons_of_mem p hq)),
            ← H.hconj p.2 (hmem p (List.mem_cons_self ..)),
            Mat.mul_add, Mat.add_mul, Mat.mul_scale, Mat.scale_mul]
    have h1 : C = Mat.mul (Mat.mul H.U (matLinComb L (fun f => augMat K f))) H.V := by
      rw [← hkron_C, ← hL_eq]; exact hkron_lin L hL_mon
    calc M0 = Mat.mul (Mat.id _) (Mat.mul M0 (Mat.id _)) := by rw [Mat.mul_id, Mat.id_mul]
         _ = Mat.mul (Mat.mul H.V H.U) (Mat.mul M0 (Mat.mul H.V H.U)) := by rw [H.hVU]
         _ = Mat.mul (Mat.mul H.V C) H.U := by simp only [C, Mat.mul_assoc]
         _ = Mat.mul (Mat.mul H.V (Mat.mul (Mat.mul H.U (matLinComb L (fun f => augMat K f))) H.V)) H.U := by rw [h1]
         _ = Mat.mul (Mat.mul (Mat.mul H.V H.U) (matLinComb L (fun f => augMat K f))) (Mat.mul H.V H.U) := by
               simp only [Mat.mul_assoc]
         _ = matLinComb L (fun f => augMat K f) := by rw [H.hVU, Mat.id_mul, Mat.mul_id]
  -- By linearity, `ell (rowVecMul w M0) = 0`!
  have hell_M0 : ell (rowVecMul w M0) = CRing.zero := by
    rw [hM0_comb]
    have hlin : ∀ Ls : List (K × (Fin (k * d + 1) → Fin (k * d + 1))),
        (∀ p ∈ Ls, A.InMonoid p.2) →
        ell (rowVecMul w (matLinComb Ls (fun f => augMat K f))) = CRing.zero := by
      intro Ls; induction Ls with
      | nil =>
        intro _
        simp only [matLinComb, List.foldl_nil, ell, rowVecMul, Mat.zero]
        exact (CRing.finSum_congr fun j => by
          have h0 : CRing.finSum (fun i : Fin (k * d) => CRing.mul (w i) CRing.zero) = CRing.zero :=
            (CRing.finSum_congr fun i => CRing.mul_zero _).trans CRing.finSum_zero
          rw [h0, CRing.zero_mul]).trans CRing.finSum_zero
      | cons p tl ih =>
        intro hmem
        rw [matLinComb_cons, rowVecMul_add_right, rowVecMul_scale_right]
        have he_add : ∀ u v : Fin (k * d) → K,
            ell (fun j => CRing.add (u j) (v j)) = CRing.add (ell u) (ell v) := by
          intro u v; simp only [ell]; rw [← CRing.finSum_add]
          apply CRing.finSum_congr; intro j; exact CRing.right_distrib _ _ _
        have he_scale : ∀ (c : K) (u : Fin (k * d) → K),
            ell (fun j => CRing.mul c (u j)) = CRing.mul c (ell u) := by
          intro c u; simp only [ell, CRing.finSum_mul_left]
          apply CRing.finSum_congr; intro j; exact CRing.mul_assoc _ _ _
        rw [he_add, he_scale, hell_f p.2 (hmem p (List.mem_cons_self ..)),
            ih (fun q hq => hmem q (List.mem_cons_of_mem p hq)), CRing.mul_zero, CRing.add_zero]
    exact hlin L hL_mon
  -- On the other hand, `ell (rowVecMul w (Mat.unit (k * d) i0 j0)) = w i0 * cvec j0 ≠ 0`!
  have hval : ell (rowVecMul w M0) = CRing.mul (w i0) (cvec j0) := by
    have hrow : rowVecMul w M0 = fun j => if j = j0 then w i0 else CRing.zero := by
      funext j; simp only [rowVecMul, M0, Mat.unit]
      by_cases hj : j = j0
      · subst hj; simp only [ite_true, and_true]
        have hterm : ∀ i : Fin (k * d),
            CRing.mul (w i) (if i = i0 then CRing.one else CRing.zero) =
              if i = i0 then w i0 else CRing.zero := by
          intro i; by_cases hi : i = i0
          · subst hi; simp only [ite_true, CRing.mul_one]
          · simp only [hi, ite_false, CRing.mul_zero]
        rw [CRing.finSum_congr hterm, CRing.finSum_single]
      · simp only [hj, ite_false]
        exact (CRing.finSum_congr fun i => by
          simp only [and_false, ite_false, CRing.mul_zero]).trans CRing.finSum_zero
    rw [hrow]; simp only [ell]
    have hterm : ∀ j : Fin (k * d),
        CRing.mul (if j = j0 then w i0 else CRing.zero) (cvec j) =
          if j = j0 then CRing.mul (w i0) (cvec j0) else CRing.zero := by
      intro j; by_cases hj : j = j0
      · subst hj; simp only [ite_true]
      · simp only [hj, ite_false, CRing.zero_mul]
    rw [CRing.finSum_congr hterm, CRing.finSum_single]
  rw [hval] at hell_M0
  have h0 : cvec j0 = CRing.zero := by
    have hmul := congrArg (CRing.mul (Field0.inv (w i0))) hell_M0
    rw [CRing.mul_zero, ← CRing.mul_assoc, CRing.mul_comm (Field0.inv (w i0)) (w i0),
        Field0.mul_inv_cancel _ hi0, CRing.one_mul] at hmul
    exact hmul
  exact hj0 h0

/-- For any nonzero ideal `K_ideal` of `M(A)`, `{H.X f | K_ideal f}` spans all of `Mat K d`,
    and in particular `K_ideal^2 ⊈ Syn(A)`. -/
theorem core_spans_all_mat {d k : Nat} {A : DFA (k * d + 1)}
    (H : HasSimpleSyncAlgebra K d k A)
    (K_ideal : (Fin (k * d + 1) → Fin (k * d + 1)) → Prop)
    (hK : IsNonzeroIdeal A K_ideal) :
    (∀ M : Mat K d, ∃ L : List (K × (Fin (k * d + 1) → Fin (k * d + 1))),
      (∀ p ∈ L, K_ideal p.2) ∧ matLinComb L H.X = M) ∧
    (∃ x y, K_ideal x ∧ K_ideal y ∧ ¬ IsReset (comp x y)) := by
  obtain ⟨x0, hx0_K, hx0_nr⟩ := hK.2
  have hX0_nz : H.X x0 ≠ Mat.zero d := fun h => hx0_nr ((H.X_zero_iff (hK.1.inMonoid x0 hx0_K)).mp h)
  have hex_rc : ∃ r0 c0 : Fin d, H.X x0 r0 c0 ≠ CRing.zero := by
    apply Classical.byContradiction; intro hno
    apply hX0_nz; apply Mat.ext; intro r c
    exact Classical.byContradiction (fun h => hno ⟨r, c, h⟩)
  obtain ⟨r0, c0, hrc_nz⟩ := hex_rc
  -- Every matrix unit `Mat.unit d i j` is a linear combination of `{H.X h | K_ideal h}`
  have hunit : ∀ i j : Fin d, ∃ L : List (K × (Fin (k * d + 1) → Fin (k * d + 1))),
      (∀ p ∈ L, K_ideal p.2) ∧ matLinComb L H.X = Mat.unit d i j := by
    intro i j
    obtain ⟨L1, hL1_m, hL1_eq⟩ := H.hspan (Mat.unit d i r0)
    obtain ⟨L2, hL2_m, hL2_eq⟩ := H.hspan (Mat.unit d c0 j)
    let inv_a := Field0.inv (H.X x0 r0 c0)
    -- Double product list `L = [(inv_a * p.1 * q.1, comp (comp p.2 x0) q.2) | p ∈ L1, q ∈ L2]`
    let L : List (K × (Fin (k * d + 1) → Fin (k * d + 1))) :=
      L1.flatMap fun p => L2.map fun q =>
        (CRing.mul inv_a (CRing.mul p.1 q.1), comp (comp p.2 x0) q.2)
    have hL_K : ∀ r ∈ L, K_ideal r.2 := by
      intro r hr; simp only [L, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨p, hp, q, hq, rfl⟩ := hr
      exact hK.1.mul_right _ q.2 (hK.1.mul_left p.2 x0 (hL1_m p hp) hx0_K) (hL2_m q hq)
    have hL_eval : matLinComb L H.X =
        Mat.scale inv_a (Mat.mul (Mat.mul (matLinComb L1 H.X) (H.X x0)) (matLinComb L2 H.X)) := by
      have hflat : ∀ (A1 : List (K × (Fin (k * d + 1) → Fin (k * d + 1)))),
          (∀ p ∈ A1, A.InMonoid p.2) →
          matLinComb (A1.flatMap fun p => L2.map fun q =>
            (CRing.mul inv_a (CRing.mul p.1 q.1), comp (comp p.2 x0) q.2)) H.X =
          Mat.scale inv_a (Mat.mul (Mat.mul (matLinComb A1 H.X) (H.X x0)) (matLinComb L2 H.X)) := by
        intro A1; induction A1 with
        | nil =>
          intro _; simp only [List.flatMap_nil, matLinComb, List.foldl_nil, Mat.zero_mul, mat_scale_zero]
        | cons p tl ih =>
          intro hmem
          simp only [List.flatMap_cons]
          rw [matLinComb_append, ih (fun q hq => hmem q (List.mem_cons_of_mem p hq))]
          rw [matLinComb_cons, Mat.add_mul, Mat.add_mul, mat_scale_add]
          congr 1
          -- Show single-p map equals `inv_a • ((p.1 • X p.2) * X x0 * matLinComb L2 X)`
          have hinner : ∀ (B2 : List (K × (Fin (k * d + 1) → Fin (k * d + 1)))),
              (∀ q ∈ B2, A.InMonoid q.2) →
              matLinComb (B2.map fun q =>
                (CRing.mul inv_a (CRing.mul p.1 q.1), comp (comp p.2 x0) q.2)) H.X =
              Mat.scale inv_a (Mat.mul (Mat.mul (Mat.scale p.1 (H.X p.2)) (H.X x0)) (matLinComb B2 H.X)) := by
            intro B2; induction B2 with
            | nil =>
              intro _; simp only [List.map_nil, matLinComb, List.foldl_nil, Mat.mul_zero, mat_scale_zero]
            | cons q bs ihb =>
              intro hmemB
              simp only [List.map_cons]
              rw [matLinComb_cons, matLinComb_cons, ihb (fun r hr => hmemB r (List.mem_cons_of_mem q hr))]
              rw [Mat.mul_add, mat_scale_add]
              congr 1
              have hp_m := hmem p (List.mem_cons_self ..)
              have hq_m := hmemB q (List.mem_cons_self ..)
              rw [H.X_comp (comp_inMonoid hp_m (hK.1.inMonoid x0 hx0_K)) hq_m,
                  H.X_comp hp_m (hK.1.inMonoid x0 hx0_K)]
              rw [Mat.scale_mul, Mat.scale_mul, Mat.mul_scale, mat_scale_scale, mat_scale_scale]
              congr 1; exact (CRing.mul_assoc inv_a p.1 q.1).symm
          exact hinner L2 hL2_m
      exact hflat L1 hL1_m
    change matLinComb L1 H.X = Mat.unit d i r0 at hL1_eq
    change matLinComb L2 H.X = Mat.unit d c0 j at hL2_eq
    rw [hL1_eq, hL2_eq, Mat.mul_assoc, Mat.unit_mul_mat_unit] at hL_eval
    rw [mat_scale_scale, CRing.mul_comm inv_a (H.X x0 r0 c0), Field0.mul_inv_cancel _ hrc_nz, mat_one_scale] at hL_eval
    exact ⟨L, hL_K, hL_eval⟩
  -- Every `M : Mat K d` is `∑_{i, j} M i j • unit d i j`, so spanned by `{H.X h | K_ideal h}`!
  have hspan_K : ∀ M : Mat K d, ∃ L : List (K × (Fin (k * d + 1) → Fin (k * d + 1))),
      (∀ p ∈ L, K_ideal p.2) ∧ matLinComb L H.X = M := by
    intro M
    let pairList : List (Fin d × Fin d) :=
      (allFin d).flatMap fun i => (allFin d).map fun j => (i, j)
    let L : List (K × (Fin (k * d + 1) → Fin (k * d + 1))) :=
      pairList.flatMap fun ij =>
        (Classical.choose (hunit ij.1 ij.2)).map fun p => (CRing.mul (M ij.1 ij.2) p.1, p.2)
    have hL_K : ∀ p ∈ L, K_ideal p.2 := by
      intro p hp; simp only [L, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨ij, _, q, hq, rfl⟩ := hp
      exact (Classical.choose_spec (hunit ij.1 ij.2)).1 q hq
    have hL_eq : matLinComb L H.X = M := by
      have hflat_unit : ∀ (ps : List (Fin d × Fin d)),
          matLinComb (ps.flatMap fun ij =>
            (Classical.choose (hunit ij.1 ij.2)).map fun p => (CRing.mul (M ij.1 ij.2) p.1, p.2)) H.X =
          ps.foldl (fun acc ij => Mat.add acc (Mat.scale (M ij.1 ij.2) (Mat.unit d ij.1 ij.2))) (Mat.zero d) := by
        intro ps; induction ps with
        | nil => rfl
        | cons ij tl ih =>
          simp only [List.flatMap_cons]
          rw [matLinComb_append, ih, ← matLinComb_scale, (Classical.choose_spec (hunit ij.1 ij.2)).2]
          have hfold_add : ∀ (Ls : List (Fin d × Fin d)) (init : Mat K d),
              Ls.foldl (fun acc p => Mat.add acc (Mat.scale (M p.1 p.2) (Mat.unit d p.1 p.2))) init =
              Mat.add init (Ls.foldl (fun acc p => Mat.add acc (Mat.scale (M p.1 p.2) (Mat.unit d p.1 p.2))) (Mat.zero d)) := by
            intro Ls; induction Ls with
            | nil => intro init; exact (mat_add_zero init).symm
            | cons b bs ihb =>
              intro init; simp only [List.foldl_cons]
              rw [ihb, ihb (Mat.add (Mat.zero d) _), mat_zero_add, mat_add_assoc]
          simp only [List.foldl_cons, mat_zero_add]
          exact (hfold_add tl _).symm
      rw [hflat_unit]
      -- Evaluate entry `(a, b)` of the foldl over `pairList`
      have hentry : ∀ (ps : List (Fin d × Fin d)) (a b : Fin d),
          (ps.foldl (fun acc ij => Mat.add acc (Mat.scale (M ij.1 ij.2) (Mat.unit d ij.1 ij.2))) (Mat.zero d)) a b =
          ps.foldl (fun acc ij => CRing.add acc (if ij = (a, b) then M a b else CRing.zero)) CRing.zero := by
        intro ps a b
        have hgen : ∀ (Ls : List (Fin d × Fin d)) (init : Mat K d),
            (Ls.foldl (fun acc ij => Mat.add acc (Mat.scale (M ij.1 ij.2) (Mat.unit d ij.1 ij.2))) init) a b =
            Ls.foldl (fun acc ij => CRing.add acc (if ij = (a, b) then M a b else CRing.zero)) (init a b) := by
          intro Ls; induction Ls with
          | nil => intro _; rfl
          | cons ij tl ih =>
            intro init; simp only [List.foldl_cons]
            rw [ih]; congr 1
            simp only [Mat.add, Mat.scale, Mat.unit]
            by_cases h : ij = (a, b)
            · subst h; simp only [ite_true, and_self, CRing.mul_one]
            · have hne : ¬ (a = ij.1 ∧ b = ij.2) := fun ⟨h1, h2⟩ => h (Prod.ext h1.symm h2.symm)
              simp only [h, hne, ite_false, CRing.mul_zero]
        exact hgen ps (Mat.zero d)
      apply Mat.ext; intro a b
      rw [hentry]
      -- `pairList` is Nodup and contains `(a, b)`
      have hpair_nd : pairList.Nodup := by
        have hnd_gen : ∀ (L1 : List (Fin d)), L1.Nodup →
            (L1.flatMap fun i => (allFin d).map fun j => (i, j)).Nodup := by
          intro L1; induction L1 with
          | nil => intro _; exact List.nodup_nil
          | cons i tl ih =>
            intro hnd
            obtain ⟨hi, htl⟩ := List.nodup_cons.mp hnd
            simp only [List.flatMap_cons, List.nodup_append]
            refine ⟨List.Pairwise.map (fun j => (i, j)) (fun {j1 j2} hne heq => hne (congrArg Prod.snd heq)) (nodup_allFin d),
                    ih htl, ?_⟩
            intro p hp q hq heq
            simp only [List.mem_map] at hp
            simp only [List.mem_flatMap, List.mem_map] at hq
            obtain ⟨j1, _, rfl⟩ := hp
            obtain ⟨i2, hi2, j2, _, rfl⟩ := hq
            have hi_eq : i = i2 := congrArg Prod.fst heq
            exact hi (hi_eq ▸ hi2)
        exact hnd_gen (allFin d) (nodup_allFin d)
      have hpair_mem : (a, b) ∈ pairList := by
        simp only [pairList, List.mem_flatMap, List.mem_map]
        exact ⟨a, mem_allFin a, b, mem_allFin b, rfl⟩
      have hfold_unique : ∀ (ps : List (Fin d × Fin d)) (x : Fin d × Fin d) (v : K),
          ps.Nodup → x ∈ ps →
          ps.foldl (fun acc ij => CRing.add acc (if ij = x then v else CRing.zero)) CRing.zero = v := by
        intro ps x v
        have hfold_shift : ∀ (Ls : List (Fin d × Fin d)) (init : K),
            Ls.foldl (fun acc ij => CRing.add acc (if ij = x then v else CRing.zero)) init =
            CRing.add init (Ls.foldl (fun acc ij => CRing.add acc (if ij = x then v else CRing.zero)) CRing.zero) := by
          intro Ls; induction Ls with
          | nil => intro init; exact (CRing.add_zero init).symm
          | cons p tl ih =>
            intro init; simp only [List.foldl_cons]
            rw [ih, ih (CRing.add CRing.zero _), CRing.zero_add, CRing.add_assoc]
        have hfold_zero : ∀ (Ls : List (Fin d × Fin d)), x ∉ Ls →
            Ls.foldl (fun acc ij => CRing.add acc (if ij = x then v else CRing.zero)) CRing.zero = CRing.zero := by
          intro Ls; induction Ls with
          | nil => intro _; rfl
          | cons p tl ih =>
            intro hnot; simp only [List.foldl_cons]
            have hne : p ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
            simp only [hne, ite_false, CRing.add_zero]
            exact ih (fun h => hnot (List.mem_cons_of_mem p h))
        induction ps with
        | nil => intro _ h; exact False.elim (List.not_mem_nil h)
        | cons p tl ih =>
          intro hnd hmem
          obtain ⟨hp_not, htl_nd⟩ := List.nodup_cons.mp hnd
          simp only [List.foldl_cons, CRing.zero_add]
          rw [hfold_shift]
          by_cases hpx : p = x
          · subst hpx; simp only [ite_true]
            rw [hfold_zero tl hp_not, CRing.add_zero]
          · simp only [hpx, ite_false, CRing.zero_add]
            have hmem_tl : x ∈ tl := by
              simp only [List.mem_cons] at hmem
              cases hmem with
              | inl h => exact False.elim (hpx h.symm)
              | inr h => exact h
            exact ih htl_nd hmem_tl
      exact hfold_unique pairList (a, b) (M a b) hpair_nd hpair_mem
    exact ⟨L, hL_K, hL_eq⟩
  refine ⟨hspan_K, ?_⟩
  -- Deduce `K_ideal^2 ⊈ Syn(A)`
  apply Classical.byContradiction; intro hno
  have hall_res : ∀ x y, K_ideal x → K_ideal y → IsReset (comp x y) := by
    intro x y hx hy
    exact Classical.byContradiction (fun hnr => hno ⟨x, y, hx, hy, hnr⟩)
  obtain ⟨L, hL_K, hL_id⟩ := hspan_K (Mat.id d)
  have hmul0 : Mat.mul (matLinComb L H.X) (matLinComb L H.X) = Mat.zero d := by
    rw [matLinComb_mul_right]
    have hzero_each : ∀ p ∈ L, Mat.mul (H.X p.2) (matLinComb L H.X) = Mat.zero d := by
      intro p hp
      rw [matLinComb_mul_left]
      have h0 : ∀ q ∈ L, Mat.mul (H.X p.2) (H.X q.2) = Mat.zero d := by
        intro q hq
        rw [← H.X_comp (hK.1.inMonoid _ (hL_K p hp)) (hK.1.inMonoid _ (hL_K q hq))]
        exact (H.X_zero_iff (comp_inMonoid (hK.1.inMonoid _ (hL_K p hp)) (hK.1.inMonoid _ (hL_K q hq)))).mpr
          (hall_res p.2 q.2 (hL_K p hp) (hL_K q hq))
      rw [matLinComb_congr L _ (fun _ => Mat.zero d) h0]
      have hcomb0 : ∀ (Ls : List (K × (Fin (k * d + 1) → Fin (k * d + 1)))),
          matLinComb Ls (fun _ => Mat.zero (R := K) d) = Mat.zero d := by
        intro Ls; induction Ls with
        | nil => rfl
        | cons a tl ih => rw [matLinComb_cons, mat_scale_zero, mat_zero_add, ih]
      exact hcomb0 L
    rw [matLinComb_congr L _ (fun _ => Mat.zero d) hzero_each]
    have hcomb0 : ∀ (Ls : List (K × (Fin (k * d + 1) → Fin (k * d + 1)))),
        matLinComb Ls (fun _ => Mat.zero (R := K) d) = Mat.zero d := by
      intro Ls; induction Ls with
      | nil => rfl
      | cons a tl ih => rw [matLinComb_cons, mat_scale_zero, mat_zero_add, ih]
    exact hcomb0 L
  rw [hL_id, Mat.id_mul] at hmul0
  have h00 := congrFun (congrFun hmul0 ⟨0, H.hd⟩) ⟨0, H.hd⟩
  simp only [Mat.id, ite_true, Mat.zero] at h00
  exact Field0.one_ne_zero h00

/-- `allFuns n m` has no duplicate functions. -/
theorem nodup_allFuns (n : Nat) : ∀ m : Nat, (allFuns n m).Nodup
  | 0 => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | m + 1 => by
    have hnd_step : ∀ (fs : List (Fin m → Fin n)), fs.Nodup →
        (fs.flatMap fun f => (allFin n).map fun y =>
          fun i : Fin (m + 1) => if h : i.val < m then f ⟨i.val, h⟩ else y).Nodup := by
      intro fs; induction fs with
      | nil => intro _; exact List.nodup_nil
      | cons f tl ih =>
        intro hnd
        obtain ⟨hf, htl⟩ := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih htl, ?_⟩
        · exact List.Pairwise.map _ (fun {y1 y2} hne heq => hne (by
            have := congrFun heq (Fin.last m)
            simp only [Fin.val_last, Nat.lt_irrefl, dite_false] at this
            exact this)) (nodup_allFin n)
        · intro g1 hg1 g2 hg2 heq
          simp only [List.mem_map] at hg1
          simp only [List.mem_flatMap, List.mem_map] at hg2
          obtain ⟨y1, _, rfl⟩ := hg1
          obtain ⟨f2, hf2, y2, _, rfl⟩ := hg2
          have hfeq : f = f2 := by
            funext i
            have := congrFun heq i.castSucc
            simp only [Fin.val_castSucc, i.isLt, dite_true] at this
            exact this
          exact hf (hfeq ▸ hf2)
    exact hnd_step (allFuns n m) (nodup_allFuns n m)

/-- Helper: `a * (-b) = -(a * b)`. -/
private theorem mul_neg_right {R : Type u} [CRing R] (a b : R) :
    CRing.mul a (CRing.neg b) = CRing.neg (CRing.mul a b) := by
  rw [CRing.mul_comm, CRing.neg_mul, CRing.mul_comm]

/-- Helper: trace of `diagId d r` is `natCast r` when `r ≤ d`. -/
theorem trace_diagId {d r : Nat} (hr : r ≤ d) :
    Mat.trace (diagId (K := K) d r) = CRing.natCast r := by
  have hgen : ∀ (m : Nat) (k : Nat), k ≤ m →
      CRing.finSum (R := K) (fun i : Fin m => if i.val < k then CRing.one else CRing.zero) = CRing.natCast k := by
    intro m; induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    | succ m ih =>
      intro k hk
      rw [finSum_succ']
      by_cases hkm : k ≤ m
      · have hnot : ¬ (Fin.last m).val < k := by simp; omega
        simp only [hnot, ite_false, CRing.add_zero]
        exact ih k hkm
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        have hlt : (Fin.last m).val < m + 1 := by simp
        simp only [hlt, ite_true]
        have hcast : CRing.finSum (R := K) (fun i : Fin m => if i.castSucc.val < m + 1 then CRing.one else CRing.zero) =
            CRing.finSum (R := K) (fun i : Fin m => if i.val < m then CRing.one else CRing.zero) := by
          apply CRing.finSum_congr; intro i
          have h1 : i.castSucc.val < m + 1 := Nat.lt_succ_of_lt i.isLt
          have h2 : i.val < m := i.isLt
          simp only [h1, h2, ite_true]
        rw [hcast, ih m (Nat.le_refl m)]; rfl
  simp only [Mat.trace, diagId, true_and]
  exact hgen d r hr

private theorem mul_diagId_left {d r : Nat} (M : Mat K d) (a b : Fin d) :
    Mat.mul (diagId d r) M a b = if a.val < r then M a b else CRing.zero := by
  simp only [Mat.mul, diagId]
  by_cases ha : a.val < r
  · simp only [ha, and_true, ite_true]
    have hterm : ∀ t : Fin d, CRing.mul (if a = t then CRing.one else CRing.zero) (M t b) =
        if t = a then M a b else CRing.zero := by
      intro t; by_cases ht : t = a
      · subst ht; simp only [ite_true, CRing.one_mul]
      · have hne : a ≠ t := fun h => ht h.symm
        simp only [ht, hne, ite_false, CRing.zero_mul]
    rw [CRing.finSum_congr hterm, CRing.finSum_single]
  · simp only [ha, and_false, ite_false]
    exact (CRing.finSum_congr fun _ => CRing.zero_mul _).trans CRing.finSum_zero

private theorem mul_diagId_right {d r : Nat} (M : Mat K d) (a b : Fin d) :
    Mat.mul M (diagId d r) a b = if b.val < r then M a b else CRing.zero := by
  simp only [Mat.mul, diagId]
  by_cases hb : b.val < r
  · simp only [hb, ite_true]
    have hterm : ∀ t : Fin d, CRing.mul (M a t) (if t = b ∧ t.val < r then CRing.one else CRing.zero) =
        if t = b then M a b else CRing.zero := by
      intro t; by_cases ht : t = b
      · subst ht; simp only [hb, and_self, ite_true, CRing.mul_one]
      · simp only [ht, false_and, ite_false, CRing.mul_zero]
    rw [CRing.finSum_congr hterm, CRing.finSum_single]
  · simp only [hb, ite_false]
    exact (CRing.finSum_congr fun t => by
      by_cases ht : t = b
      · subst ht; simp only [hb, and_false, ite_false, CRing.mul_zero]
      · simp only [ht, false_and, ite_false, CRing.mul_zero]).trans CRing.finSum_zero

private theorem diagId_zero_of_ge {d r : Nat} (s t : Fin d) (ht : r ≤ t.val) :
    diagId (K := K) d r s t = CRing.zero := by
  simp only [diagId]
  by_cases hst : s = t
  · subst hst; have hnot : ¬ s.val < r := by omega
    simp only [hnot, and_false, ite_false]
  · simp only [hst, false_and, ite_false]

/-- Helper: `Mat.trace` is invariant under similarity `P * M * Q` when `Q * P = I`. -/
theorem trace_similar {m : Nat} (M P Q : Mat K m) (hQP : Mat.mul Q P = Mat.id m) :
    Mat.trace (Mat.mul (Mat.mul P M) Q) = Mat.trace M := by
  rw [Mat.mul_assoc, Mat.trace_mul_comm P (Mat.mul M Q), Mat.mul_assoc, hQP, Mat.mul_id]

/-- **Main Structural Theorem**: If `A` is a non-simple synchronizing automaton whose
    synchronized algebra is simple (`R_K(A) ≃ M_d(K)` over a char-0 field `K`),
    then `A` has two nontrivial congruences with trivial intersection, hence NO monolith! -/
theorem no_monolith_of_non_simple_simple_algebra {d k : Nat} (A : DFA (k * d + 1))
    (H : HasSimpleSyncAlgebra K d k A) (hns : ¬ A.IsSimpleDFA) :
    ¬ A.HasMonolith := by
  have hd := H.hd
  have hk2 : 2 ≤ k := k_ge_two_of_not_simple H hns
  have hn2 : 2 ≤ k * d + 1 := by
    have : 1 ≤ k * d := Nat.mul_pos (by omega) hd
    omega
  -- Step 1: Obtain a 0-minimal ideal `K_ideal` and its core idempotent `e` + local group `G_e`
  obtain ⟨K_ideal, hK_min⟩ := exists_zero_minimal_ideal A hn2
  obtain ⟨hspan_K, hK2⟩ := core_spans_all_mat H K_ideal hK_min.1
  obtain ⟨e, he_K, he_nr, he_idem, hG_inv, hG_closed⟩ := core_idempotent_and_group A K_ideal hK_min hK2
  let G_e : (Fin (k * d + 1) → Fin (k * d + 1)) → Prop :=
    fun g => K_ideal g ∧ ¬ IsReset g ∧ comp e g = g ∧ comp g e = g
  have he_G : G_e e := ⟨he_K, he_nr, he_idem, he_idem⟩
  have he_mon : A.InMonoid e := hK_min.1.1.inMonoid e he_K
  -- Step 2: Diagonalize the nonzero idempotent `E0 = H.X e` via `idempotent_split`
  let E0 := H.X e
  have hE0_idem : Mat.mul E0 E0 = E0 := by rw [← H.X_comp he_mon he_mon, he_idem]
  have hE0_nz : E0 ≠ Mat.zero d := fun h => he_nr ((H.X_zero_iff he_mon).mp h)
  obtain ⟨r, P, Q, hr1, hrd, hPQ, hQP, hPE0Q⟩ := idempotent_split E0 hE0_idem hE0_nz
  rw [← Mat.mul_assoc] at hPE0Q
  -- Step 3: Compute `|Fix(e)| = k * r + 1`
  let Flist := (allFin (k * d + 1)).filter (fun q => decide (e q = q))
  have hF_nodup : Flist.Nodup := (nodup_allFin _).filter _
  have hF_mem_iff : ∀ q : Fin (k * d + 1), q ∈ Flist ↔ e q = q := by
    intro q; simp only [Flist, List.mem_filter, decide_eq_true_eq, mem_allFin, true_and]
  have htr_e := augMat_trace_idem (K := K) e he_idem
  have htr_eq : Mat.trace (augMat K e) = CRing.intCast ((k * r : Nat) : Int) := by
    have h1 : Mat.trace (Mat.kronId E0 k) = Mat.trace (augMat K e) := by
      rw [← H.hconj e he_mon]; exact trace_similar (augMat K e) H.U H.V H.hVU
    rw [← h1, Mat.trace_kronId]
    have htr_E0 : Mat.trace E0 = CRing.natCast r := by
      have h2 : Mat.trace (Mat.mul (Mat.mul P E0) Q) = Mat.trace E0 := trace_similar E0 P Q hQP
      rw [← h2, hPE0Q, trace_diagId hrd]
    rw [htr_E0]
    have hmul_nat : ∀ a b : Nat, CRing.mul (CRing.natCast (R := K) a) (CRing.natCast b) = CRing.natCast (a * b) := by
      intro a; induction a with
      | zero => intro b; simp only [CRing.natCast, Nat.zero_mul, CRing.zero_mul]
      | succ a iha =>
        intro b; simp only [CRing.natCast, Nat.succ_mul]
        rw [CRing.right_distrib, CRing.one_mul, iha b]
        have hadd_nat : ∀ x y : Nat, CRing.add (CRing.natCast (R := K) x) (CRing.natCast y) = CRing.natCast (x + y) := by
          intro x y; induction y with
          | zero => simp only [CRing.natCast, Nat.add_zero, CRing.add_zero]
          | succ y ihy => simp only [CRing.natCast]; rw [← CRing.add_assoc, ihy]; rfl
        exact hadd_nat (a * b) b
    rw [hmul_nat]; rfl
  have hF_len : Flist.length = k * r + 1 := by
    have hcast_eq : CRing.intCast (R := K) ((Flist.length : Int) - 1) = CRing.intCast ((k * r : Nat) : Int) :=
      htr_e.2.symm.trans htr_eq
    have hint_eq := Field0.intCast_injective hcast_eq
    have hge1 := htr_e.1
    omega
  -- Step 4: Corner representation `Ag g : Mat K r` of `G_e`, spanning all of `Mat K r`
  let Ag : (Fin (k * d + 1) → Fin (k * d + 1)) → Mat K r :=
    fun g i j => Mat.mul (Mat.mul P (H.X g)) Q ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrd⟩
                                               ⟨j.val, Nat.lt_of_lt_of_le j.isLt hrd⟩
  have hPXgQ_zero : ∀ g, G_e g → ∀ i j : Fin d, (r ≤ i.val ∨ r ≤ j.val) →
      Mat.mul (Mat.mul P (H.X g)) Q i j = CRing.zero := by
    intro g hg i j hij
    have hg_mon := hK_min.1.1.inMonoid g hg.1
    have hfix : Mat.mul (Mat.mul P (H.X g)) Q =
        Mat.mul (Mat.mul (diagId d r) (Mat.mul (Mat.mul P (H.X g)) Q)) (diagId d r) := by
      rw [← hPE0Q]
      have h1 : Mat.mul (Mat.mul (Mat.mul (Mat.mul P E0) Q) (Mat.mul (Mat.mul P (H.X g)) Q)) (Mat.mul (Mat.mul P E0) Q) =
          Mat.mul (Mat.mul P (Mat.mul (Mat.mul E0 (H.X g)) E0)) Q := by
        calc Mat.mul (Mat.mul (Mat.mul (Mat.mul P E0) Q) (Mat.mul (Mat.mul P (H.X g)) Q)) (Mat.mul (Mat.mul P E0) Q)
            = Mat.mul (Mat.mul P (Mat.mul E0 (Mat.mul (Mat.mul Q P) (Mat.mul (H.X g) (Mat.mul (Mat.mul Q P) E0))))) Q := by
              simp only [Mat.mul_assoc]
          _ = Mat.mul (Mat.mul P (Mat.mul (Mat.mul E0 (H.X g)) E0)) Q := by
              rw [hQP, Mat.id_mul, Mat.id_mul]; simp only [Mat.mul_assoc]
      rw [h1]
      have h2 : Mat.mul (Mat.mul E0 (H.X g)) E0 = H.X g := by
        rw [← H.X_comp he_mon hg_mon, hg.2.2.1, ← H.X_comp hg_mon he_mon, hg.2.2.2]
      rw [h2]
    rw [hfix, mul_diagId_right, mul_diagId_left]
    cases hij with
    | inl hi => have hni : ¬ i.val < r := by omega
                simp only [hni, ite_false]; split <;> rfl
    | inr hj => have hnj : ¬ j.val < r := by omega
                simp only [hnj, ite_false]
  -- `{Ag g | G_e g}` spans all of `Mat K r`!
  have hspan_G : ∀ M : Mat K r, ∃ L : List (K × (Fin (k * d + 1) → Fin (k * d + 1))),
      (∀ p ∈ L, G_e p.2) ∧ matLinComb L Ag = M := by
    intro M
    let Mpad : Mat K d := fun i j =>
      if hi : i.val < r then if hj : j.val < r then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else CRing.zero else CRing.zero
    let Mtarget : Mat K d := Mat.mul (Mat.mul Q Mpad) P
    obtain ⟨L0, hL0_K, hL0_eq⟩ := hspan_K Mtarget
    -- Sandwich every element of `L0` by `e`: `g = comp (comp e p.2) e`, and drop reset terms!
    letI : DecidablePred (fun f : Fin (k * d + 1) → Fin (k * d + 1) => ¬ IsReset f) :=
      fun f => Classical.propDecidable _
    let L1 := L0.map fun p => (p.1, comp (comp e p.2) e)
    let L := L1.filter fun p => decide (¬ IsReset p.2)
    have hL_G : ∀ p ∈ L, G_e p.2 := by
      intro p hp
      simp only [L, L1, List.mem_filter, List.mem_map, decide_eq_true_eq] at hp
      obtain ⟨⟨q, hq, rfl⟩, hnr⟩ := hp
      refine ⟨hK_min.1.1.mul_right _ e (hK_min.1.1.mul_left e q.2 he_mon (hL0_K q hq)) he_mon, hnr, ?_, ?_⟩
      · change comp (comp e e) (comp q.2 e) = comp (comp e q.2) e; rw [he_idem]; rfl
      · change comp (comp e q.2) (comp e e) = comp (comp e q.2) e; rw [he_idem]
    -- Show `matLinComb L Ag = M`
    have hL_eval : matLinComb L H.X = Mat.mul (Mat.mul E0 Mtarget) E0 := by
      have hfilt_drop : ∀ (Ls : List (K × (Fin (k * d + 1) → Fin (k * d + 1)))),
          (∀ p ∈ Ls, A.InMonoid p.2) →
          matLinComb (Ls.filter fun p => decide (¬ IsReset p.2)) H.X = matLinComb Ls H.X := by
        intro Ls; induction Ls with
        | nil => intro _; rfl
        | cons p tl ih =>
          intro hmem
          simp only [List.filter_cons]
          by_cases hnr : ¬ IsReset p.2
          · simp only [decide_eq_true hnr, ite_true]
            rw [matLinComb_cons, matLinComb_cons, ih (fun q hq => hmem q (List.mem_cons_of_mem p hq))]
          · simp only [decide_eq_false hnr, Bool.false_eq_true, ite_false]
            have hres : IsReset p.2 := Classical.byContradiction hnr
            have hX0 : H.X p.2 = Mat.zero d := (H.X_zero_iff (hmem p (List.mem_cons_self ..))).mpr hres
            rw [matLinComb_cons, hX0, mat_scale_zero, mat_zero_add,
                ih (fun q hq => hmem q (List.mem_cons_of_mem p hq))]
      have hL1_mon : ∀ p ∈ L1, A.InMonoid p.2 := by
        intro p hp; simp only [L1, List.mem_map] at hp
        obtain ⟨q, hq, hpq⟩ := hp
        have hp2 : p.2 = comp (comp e q.2) e := (congrArg Prod.snd hpq).symm
        rw [hp2]
        exact comp_inMonoid (comp_inMonoid he_mon (hK_min.1.1.inMonoid q.2 (hL0_K q hq))) he_mon
      rw [hfilt_drop L1 hL1_mon]
      have hmap_eval : ∀ (Ls : List (K × (Fin (k * d + 1) → Fin (k * d + 1)))),
          (∀ p ∈ Ls, A.InMonoid p.2) →
          matLinComb (Ls.map fun p => (p.1, comp (comp e p.2) e)) H.X =
          Mat.mul (Mat.mul E0 (matLinComb Ls H.X)) E0 := by
        intro Ls; induction Ls with
        | nil => intro _; simp only [List.map_nil, matLinComb, List.foldl_nil, Mat.mul_zero, Mat.zero_mul]
        | cons p tl ih =>
          intro hmem
          simp only [List.map_cons]
          rw [matLinComb_cons, matLinComb_cons, Mat.mul_add, Mat.add_mul,
              Mat.mul_scale, Mat.scale_mul, ih (fun q hq => hmem q (List.mem_cons_of_mem p hq))]
          have hp_m := hmem p (List.mem_cons_self ..)
          rw [H.X_comp (comp_inMonoid he_mon hp_m) he_mon, H.X_comp he_mon hp_m]
      rw [hmap_eval L0 (fun q hq => hK_min.1.1.inMonoid q.2 (hL0_K q hq)), hL0_eq]
    have hP_eval : Mat.mul (Mat.mul P (matLinComb L H.X)) Q = Mpad := by
      rw [hL_eval]
      have h1 : Mat.mul (Mat.mul P (Mat.mul (Mat.mul E0 Mtarget) E0)) Q =
          Mat.mul (Mat.mul (diagId d r) Mpad) (diagId d r) := by
        rw [← hPE0Q]
        calc Mat.mul (Mat.mul P (Mat.mul (Mat.mul E0 (Mat.mul (Mat.mul Q Mpad) P)) E0)) Q
            = Mat.mul (Mat.mul (Mat.mul (Mat.mul P E0) Q) Mpad) (Mat.mul (Mat.mul P E0) Q) := by
              simp only [Mat.mul_assoc]
          _ = Mat.mul (Mat.mul (Mat.mul (Mat.mul P E0) Q) Mpad) (Mat.mul (Mat.mul P E0) Q) := rfl
      rw [h1]
      apply Mat.ext; intro i j
      rw [mul_diagId_right, mul_diagId_left]
      simp only [Mpad]
      by_cases hi : i.val < r <;> by_cases hj : j.val < r <;> simp [hi, hj]
    refine ⟨L, hL_G, ?_⟩
    apply Mat.ext; intro i j
    have hlin_Ag : ∀ (Ls : List (K × (Fin (k * d + 1) → Fin (k * d + 1)))),
        matLinComb Ls Ag i j =
        Mat.mul (Mat.mul P (matLinComb Ls H.X)) Q ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrd⟩
                                                  ⟨j.val, Nat.lt_of_lt_of_le j.isLt hrd⟩ := by
      intro Ls; induction Ls with
      | nil => simp only [matLinComb, List.foldl_nil, Mat.mul_zero, Mat.zero_mul, Mat.zero]
      | cons p tl ih =>
        rw [matLinComb_cons, matLinComb_cons, Mat.mul_add, Mat.add_mul, Mat.mul_scale, Mat.scale_mul]
        simp only [Mat.add, Mat.scale, ih, Ag]
    rw [hlin_Ag L, hP_eval]
    simp only [Mpad, i.isLt, j.isLt, dite_true]
  -- Useful invertible composite matrix `W := H.V * kronId Q k` and its inverse `Winv := kronId P k * H.U`
  let W : Mat K (k * d) := Mat.mul H.V (Mat.kronId Q k)
  let Winv : Mat K (k * d) := Mat.mul (Mat.kronId P k) H.U
  have hW_Winv : Mat.mul W Winv = Mat.id (k * d) := by
    calc Mat.mul (Mat.mul H.V (Mat.kronId Q k)) (Mat.mul (Mat.kronId P k) H.U)
        = Mat.mul H.V (Mat.mul (Mat.mul (Mat.kronId Q k) (Mat.kronId P k)) H.U) := by simp only [Mat.mul_assoc]
      _ = Mat.mul H.V (Mat.mul (Mat.id (k * d)) H.U) := by rw [kronId_mul hd, hQP, kronId_id hd]
      _ = Mat.id (k * d) := by rw [Mat.id_mul, H.hVU]
  have hWinv_W : Mat.mul Winv W = Mat.id (k * d) := by
    calc Mat.mul (Mat.mul (Mat.kronId P k) H.U) (Mat.mul H.V (Mat.kronId Q k))
        = Mat.mul (Mat.kronId P k) (Mat.mul (Mat.mul H.U H.V) (Mat.kronId Q k)) := by simp only [Mat.mul_assoc]
      _ = Mat.mul (Mat.kronId P k) (Mat.kronId Q k) := by rw [H.hUV, Mat.id_mul]
      _ = Mat.id (k * d) := by rw [kronId_mul hd, hPQ, kronId_id hd]
  have hW_conj : ∀ f, A.InMonoid f →
      Mat.mul (augMat K f) W = Mat.mul W (Mat.kronId (Mat.mul (Mat.mul P (H.X f)) Q) k) := by
    intro f hf
    have h1 := H.hconj f hf
    calc Mat.mul (augMat K f) (Mat.mul H.V (Mat.kronId Q k))
        = Mat.mul (Mat.id _) (Mat.mul (augMat K f) (Mat.mul H.V (Mat.kronId Q k))) := (Mat.id_mul _).symm
      _ = Mat.mul (Mat.mul H.V H.U) (Mat.mul (augMat K f) (Mat.mul H.V (Mat.kronId Q k))) := by rw [H.hVU]
      _ = Mat.mul H.V (Mat.mul (Mat.mul (Mat.mul H.U (augMat K f)) H.V) (Mat.kronId Q k)) := by simp only [Mat.mul_assoc]
      _ = Mat.mul H.V (Mat.mul (Mat.kronId (H.X f) k) (Mat.kronId Q k)) := by rw [h1]
      _ = Mat.mul (Mat.mul H.V (Mat.id _)) (Mat.mul (Mat.kronId (H.X f) k) (Mat.kronId Q k)) := by rw [Mat.mul_id]
      _ = Mat.mul (Mat.mul H.V (Mat.mul (Mat.kronId Q k) (Mat.kronId P k))) (Mat.mul (Mat.kronId (H.X f) k) (Mat.kronId Q k)) := by
            have hQP_k : Mat.mul (Mat.kronId Q k) (Mat.kronId P k) = Mat.id (k * d) := by
              rw [kronId_mul hd, hQP, kronId_id hd]
            rw [hQP_k]
      _ = Mat.mul W (Mat.mul (Mat.mul (Mat.kronId P k) (Mat.kronId (H.X f) k)) (Mat.kronId Q k)) := by
            simp only [W, Mat.mul_assoc]
      _ = Mat.mul W (Mat.kronId (Mat.mul (Mat.mul P (H.X f)) Q) k) := by
            rw [kronId_mul hd, kronId_mul hd]
  -- Step 5: Prove `r = 1`!
  have hr_eq_1 : r = 1 := by
    apply Classical.byContradiction; intro hr_ne1
    have hr2 : 2 ≤ r := by omega
    -- Check if `G_e` acts transitively on `Flist`
    by_cases htrans : ∀ x ∈ Flist, ∀ y ∈ Flist, ∃ g, G_e g ∧ g x = y
    · -- CASE B: `G_e` acts transitively on `Flist`!
      -- Build `Glist` of all elements of `G_e`, apply `exists_derangement_of_transitive`
      letI : DecidablePred G_e := fun g => Classical.propDecidable _
      let Glist := (allFuns (k * d + 1) (k * d + 1)).filter (fun g => decide (G_e g))
      have hG_nodup : Glist.Nodup := (nodup_allFuns _ _).filter _
      have hG_mem_iff : ∀ g, g ∈ Glist ↔ G_e g := by
        intro g; simp only [Glist, List.mem_filter, decide_eq_true_eq, mem_allFuns, true_and]
      have hF_ge2 : 2 ≤ Flist.length := by
        have : 2 ≤ k * r := Nat.mul_le_mul (by omega : 1 ≤ k) hr2
        omega
      have hG_act : ∀ g ∈ Glist, ∀ x ∈ Flist, g x ∈ Flist := by
        intro g hg x hx
        have hge := (hG_mem_iff g).mp hg
        rw [hF_mem_iff] at hx ⊢
        have : e (g x) = g x := congrFun hge.2.2.2 x
        exact this
      have hG_mul : ∀ g1 ∈ Glist, ∀ g2 ∈ Glist, comp g1 g2 ∈ Glist := by
        intro g1 hg1 g2 hg2
        have h1 := (hG_mem_iff g1).mp hg1
        have h2 := (hG_mem_iff g2).mp hg2
        rw [hG_mem_iff]
        refine ⟨hK_min.1.1.mul_right g1 g2 h1.1 (hK_min.1.1.inMonoid g2 h2.1),
                hG_closed g1 g2 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2, ?_, ?_⟩
        · change comp (comp e g1) g2 = comp g1 g2; rw [h1.2.2.1]
        · change comp g1 (comp g2 e) = comp g1 g2; rw [h2.2.2.2]
      obtain ⟨g, hg_mem, hg_der⟩ := exists_derangement_of_transitive Glist Flist
        hG_nodup hF_nodup hF_ge2 e ((hG_mem_iff e).mpr he_G)
        (fun x hx => (hF_mem_iff x).mp hx) hG_act hG_mul
        (fun g hg => ((hG_mem_iff g).mp hg).2.2.2)
        (fun g hg => by
          have h := (hG_mem_iff g).mp hg
          obtain ⟨gi, hgi_K, hgi_nr, hgi_l, hgi_r, h1, h2⟩ := hG_inv g h.1 h.2.1 h.2.2.1 h.2.2.2
          exact ⟨gi, (hG_mem_iff gi).mpr ⟨hgi_K, hgi_nr, hgi_l, hgi_r⟩, h1, h2⟩)
        (fun x hx y hy => by
          obtain ⟨g0, hg0, hxy⟩ := htrans x hx y hy
          exact ⟨g0, (hG_mem_iff g0).mpr hg0, hxy⟩)
      have hg_G : G_e g := (hG_mem_iff g).mp hg_mem
      have hg_mon : A.InMonoid g := hK_min.1.1.inMonoid g hg_G.1
      -- Split `Flist = p0 :: rest` with `rest.length = k * r`
      cases hFl_eq : Flist with
      | nil => rw [hFl_eq] at hF_len; simp at hF_len
      | cons p0 rest =>
        have hrest_len : rest.length = k * r := by rw [hFl_eq, List.length_cons] at hF_len; omega
        have hp0_not_rest : p0 ∉ rest := (List.nodup_cons.mp (hFl_eq ▸ hF_nodup)).1
        have hrest_nd : rest.Nodup := (List.nodup_cons.mp (hFl_eq ▸ hF_nodup)).2
        let fIdx : Fin (k * r) → Fin (k * d + 1) := fun i => rest[i.val]'(by omega)
        have hfIdx_mem : ∀ i : Fin (k * r), fIdx i ∈ Flist := by
          intro i; rw [hFl_eq]; exact List.mem_cons_of_mem p0 (List.getElem_mem _)
        have hfIdx_ne_p0 : ∀ i : Fin (k * r), fIdx i ≠ p0 := by
          intro i heq; exact hp0_not_rest (heq ▸ List.getElem_mem _)
        have hfIdx_inj : ∀ i j : Fin (k * r), fIdx i = fIdx j → i = j := by
          intro i j heq
          have hnodup_get : ∀ (L : List (Fin (k * d + 1))), L.Nodup →
              ∀ (a b : Nat) (ha : a < L.length) (hb : b < L.length), L[a]'ha = L[b]'hb → a = b := by
            intro L; induction L with
            | nil => intro _ a _ ha; exact False.elim (Nat.not_lt_zero _ ha)
            | cons x tl ihL =>
              intro hnd a b ha hb hget
              obtain ⟨hx, htl⟩ := List.nodup_cons.mp hnd
              cases a with
              | zero =>
                cases b with
                | zero => rfl
                | succ b' =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hget
                  exact False.elim (hx (hget ▸ List.getElem_mem _))
              | succ a' =>
                cases b with
                | zero =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hget
                  exact False.elim (hx (hget.symm ▸ List.getElem_mem _))
                | succ b' =>
                  simp only [List.getElem_cons_succ] at hget
                  exact congrArg Nat.succ (ihL htl a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) hget)
          exact Fin.ext (hnodup_get rest hrest_nd i.val j.val (by omega) (by omega) heq)
        have hp0_F : p0 ∈ Flist := by rw [hFl_eq]; exact List.mem_cons_self ..
        -- Build integer matrix `Mg : Mat K (k * r)` of `g` on `Aug_K(F)` in basis `{δ_{fIdx i} - δ_{p0}}`
        let Mg : Mat K (k * r) := fun i j =>
          CRing.sub (if g (fIdx i) = fIdx j then CRing.one else CRing.zero)
                    (if g p0 = fIdx j then CRing.one else CRing.zero)
        have hMg_int : ∀ i j, IsInt (Mg i j) := by
          intro i j; simp only [Mg, CRing.sub]
          by_cases h1 : g (fIdx i) = fIdx j <;> by_cases h2 : g p0 = fIdx j
          · refine ⟨0, ?_⟩; simp only [h1, h2, ite_true, CRing.add_right_neg]; rfl
          · refine ⟨1, ?_⟩; simp only [h1, h2, ite_true, ite_false, CRing.neg_zero, CRing.add_zero]
            change CRing.one = CRing.add CRing.zero CRing.one; rw [CRing.zero_add]
          · refine ⟨-1, ?_⟩; simp only [h1, h2, ite_true, ite_false, CRing.zero_add]
            change CRing.neg CRing.one = CRing.neg (CRing.add CRing.zero CRing.one); rw [CRing.zero_add]
          · refine ⟨0, ?_⟩; simp only [h1, h2, ite_false, CRing.neg_zero, CRing.add_zero]; rfl
        -- `trace Mg = -1` because `g` is a derangement on `Flist`!
        have hMg_tr : Mat.trace Mg = CRing.neg CRing.one := by
          have hgp0_F : g p0 ∈ Flist := hG_act g hg_mem p0 hp0_F
          have hgp0_ne : g p0 ≠ p0 := hg_der p0 hp0_F
          have hgp0_rest : g p0 ∈ rest := by
            rw [hFl_eq, List.mem_cons] at hgp0_F
            cases hgp0_F with
            | inl h => exact False.elim (hgp0_ne h)
            | inr h => exact h
          obtain ⟨idx_gp0, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hgp0_rest
          let j0 : Fin (k * r) := ⟨idx_gp0, by omega⟩
          have hj0_eq : fIdx j0 = g p0 := hidx_eq
          simp only [Mat.trace, Mg, CRing.sub]
          have hterm : ∀ i : Fin (k * r),
              CRing.add (if g (fIdx i) = fIdx i then (CRing.one : K) else CRing.zero)
                        (CRing.neg (if g p0 = fIdx i then CRing.one else CRing.zero)) =
              if i = j0 then CRing.neg CRing.one else CRing.zero := by
            intro i
            have hne_fix : g (fIdx i) ≠ fIdx i := hg_der (fIdx i) (hfIdx_mem i)
            simp only [hne_fix, ite_false, CRing.zero_add]
            by_cases hi : i = j0
            · subst hi; simp only [hj0_eq, ite_true]
            · have hne : g p0 ≠ fIdx i := fun h => hi (hfIdx_inj i j0 (h.symm.trans hj0_eq.symm))
              simp only [hi, hne, ite_false, CRing.neg_zero]
          rw [CRing.finSum_congr hterm, CRing.finSum_single]
        -- Helper: for any `z ∈ Flist`, `diffVec K z p0 = ∑_j [z = fIdx j] • diffVec K (fIdx j) p0`
        have hdiff_decomp : ∀ z ∈ Flist, ∀ c : Fin (k * d),
            diffVec K z p0 c =
            CRing.finSum (fun j : Fin (k * r) =>
              CRing.mul (if z = fIdx j then CRing.one else CRing.zero) (diffVec K (fIdx j) p0 c)) := by
          intro z hz c
          rw [hFl_eq, List.mem_cons] at hz
          cases hz with
          | inl hz0 =>
            rw [hz0]
            simp only [diffVec, CRing.sub, CRing.add_right_neg]
            symm
            exact (CRing.finSum_congr fun j => by
              have hne : p0 ≠ fIdx j := fun h => hfIdx_ne_p0 j h.symm
              simp only [hne, ite_false, CRing.zero_mul]).trans CRing.finSum_zero
          | inr hz_rest =>
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz_rest
            let jz : Fin (k * r) := ⟨idx, by omega⟩
            have hjz : z = fIdx jz := hidx_eq.symm
            rw [hjz]
            symm
            have hterm : ∀ j : Fin (k * r),
                CRing.mul (if fIdx jz = fIdx j then CRing.one else CRing.zero) (diffVec K (fIdx j) p0 c) =
                if j = jz then diffVec K (fIdx jz) p0 c else CRing.zero := by
              intro j; by_cases hj : j = jz
              · subst hj; simp only [ite_true, CRing.one_mul]
              · have hne : fIdx jz ≠ fIdx j := fun h => hj (hfIdx_inj j jz h.symm)
                simp only [hj, hne, ite_false, CRing.zero_mul]
            rw [CRing.finSum_congr hterm, CRing.finSum_single]
        -- Hence `rowVecMul (diffVec K (fIdx i) p0) (augMat K g) = ∑_j Mg i j • diffVec K (fIdx j) p0`!
        have hMg_diff : ∀ (i : Fin (k * r)) (c : Fin (k * d)),
            rowVecMul (diffVec K (fIdx i) p0) (augMat K g) c =
            CRing.finSum (fun j : Fin (k * r) => CRing.mul (Mg i j) (diffVec K (fIdx j) p0 c)) := by
          intro i c
          rw [diffVec_mul_augMat]
          -- `diffVec K a b = diffVec K a p0 - diffVec K b p0`
          have hsub_diff : ∀ (a b : Fin (k * d + 1)),
              diffVec K a b c = CRing.sub (diffVec K a p0 c) (diffVec K b p0 c) := by
            intro a b; simp only [diffVec, CRing.sub, CRing.neg_add, CRing.neg_neg]
            let va : K := if a = c.succ then CRing.one else CRing.zero
            let vb : K := if b = c.succ then CRing.one else CRing.zero
            let vp : K := if p0 = c.succ then CRing.one else CRing.zero
            change CRing.add va (CRing.neg vb) = CRing.add (CRing.add va (CRing.neg vp)) (CRing.add (CRing.neg vb) vp)
            symm
            calc CRing.add (CRing.add va (CRing.neg vp)) (CRing.add (CRing.neg vb) vp)
                = CRing.add (CRing.add va (CRing.neg vb)) (CRing.add (CRing.neg vp) vp) := by
                  rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg vp),
                      CRing.add_comm (CRing.neg vp) (CRing.neg vb),
                      CRing.add_assoc (CRing.neg vb), ← CRing.add_assoc]
              _ = CRing.add va (CRing.neg vb) := by rw [CRing.add_left_neg, CRing.add_zero]
          rw [hsub_diff, CRing.sub,
              hdiff_decomp (g (fIdx i)) (hG_act g hg_mem _ (hfIdx_mem i)) c,
              hdiff_decomp (g p0) (hG_act g hg_mem p0 hp0_F) c,
              ← finSum_neg', ← CRing.finSum_add]
          apply CRing.finSum_congr; intro j
          simp only [Mg, CRing.sub, CRing.right_distrib, CRing.neg_mul]
        -- Build `(k * r) × (k * r)` matrix `T` with rows = active coordinates of `diffVec K (fIdx i) p0 * W`
        let actIdx : Fin (k * r) → Fin (k * d) := fun idx =>
          ⟨(idx.val / r) * d + (idx.val % r), by
            have hb : idx.val / r < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k r))
            have ht : idx.val % r < d := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < r)) hrd
            exact kronId_block_idx_lt ⟨idx.val / r, hb⟩ ⟨idx.val % r, ht⟩⟩
        let T : Mat K (k * r) := fun i j => rowVecMul (diffVec K (fIdx i) p0) W (actIdx j)
        -- For every `i`, `rowVecMul (diffVec K (fIdx i) p0) W` vanishes outside the active coordinates!
        have hW_vanish : ∀ (i : Fin (k * r)) (b : Fin k) (t : Fin d), r ≤ t.val →
            rowVecMul (diffVec K (fIdx i) p0) W ⟨b.val * d + t.val, kronId_block_idx_lt b t⟩ = CRing.zero := by
          intro i b t ht
          have he_fix_i : e (fIdx i) = fIdx i := (hF_mem_iff _).mp (hfIdx_mem i)
          have he_fix_0 : e p0 = p0 := (hF_mem_iff _).mp hp0_F
          have h1 : rowVecMul (diffVec K (fIdx i) p0) W =
              rowVecMul (rowVecMul (diffVec K (fIdx i) p0) W) (Mat.kronId (diagId d r) k) := by
            conv => rhs; rw [rowVecMul_assoc, ← hPE0Q, ← hW_conj e he_mon, ← rowVecMul_assoc,
                             diffVec_mul_augMat, he_fix_i, he_fix_0]
          rw [congrFun h1 ⟨b.val * d + t.val, kronId_block_idx_lt b t⟩, rowVecMul_kronId hd]
          exact (CRing.finSum_congr fun s => by rw [diagId_zero_of_ge s t ht, CRing.mul_zero]).trans CRing.finSum_zero
        -- Show `Mg * T = T * kronId (Ag g) k`!
        have hMT_eq : Mat.mul Mg T = Mat.mul T (Mat.kronId (Ag g) k) := by
          apply Mat.ext; intro i j
          -- LHS = `(rowVecMul (diffVec K (fIdx i) p0) (augMat K g * W)) (actIdx j)`
          have hlhs : Mat.mul Mg T i j = rowVecMul (diffVec K (fIdx i) p0) (Mat.mul (augMat K g) W) (actIdx j) := by
            rw [← rowVecMul_assoc]
            symm
            change CRing.finSum (fun c : Fin (k * d) => CRing.mul (rowVecMul (diffVec K (fIdx i) p0) (augMat K g) c) (W c (actIdx j))) =
              CRing.finSum (fun t : Fin (k * r) => CRing.mul (Mg i t) (CRing.finSum fun c : Fin (k * d) => CRing.mul (diffVec K (fIdx t) p0 c) (W c (actIdx j))))
            have h1 : CRing.finSum (fun c : Fin (k * d) => CRing.mul (rowVecMul (diffVec K (fIdx i) p0) (augMat K g) c) (W c (actIdx j))) =
                CRing.finSum (fun c : Fin (k * d) =>
                  CRing.finSum (fun t : Fin (k * r) => CRing.mul (Mg i t) (CRing.mul (diffVec K (fIdx t) p0 c) (W c (actIdx j))))) := by
              apply CRing.finSum_congr; intro c
              rw [hMg_diff i c, CRing.finSum_mul_right]
              exact CRing.finSum_congr fun t => CRing.mul_assoc _ _ _
            rw [h1, CRing.finSum_comm]
            exact CRing.finSum_congr fun t => (CRing.finSum_mul_left _ _).symm
          rw [hlhs, hW_conj g hg_mon, ← rowVecMul_assoc]
          -- Evaluate `(rowVecMul v (kronId (P X_g Q) k)) (actIdx j)` where `v = diffVec * W`
          let bj : Fin k := ⟨j.val / r, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm k r))⟩
          let tj : Fin r := ⟨j.val % r, Nat.mod_lt _ (by omega : 0 < r)⟩
          let tjd : Fin d := ⟨tj.val, Nat.lt_of_lt_of_le tj.isLt hrd⟩
          have hact_j : actIdx j = ⟨bj.val * d + tjd.val, kronId_block_idx_lt bj tjd⟩ := rfl
          rw [hact_j, rowVecMul_kronId hd]
          -- On RHS: `Mat.mul T (kronId (Ag g) k) i j`
          simp only [Mat.mul]
          rw [finSum_block_split k r]
          have hjb : j = ⟨bj.val * r + tj.val, kronId_block_idx_lt bj tj⟩ :=
            Fin.ext (by change j.val = j.val / r * r + j.val % r; rw [Nat.mul_comm (j.val / r) r]; exact (Nat.div_add_mod j.val r).symm)
          have hrhs_block : CRing.finSum (fun b : Fin k =>
              CRing.finSum (fun s : Fin r =>
                CRing.mul (T i ⟨b.val * r + s.val, kronId_block_idx_lt b s⟩)
                          (Mat.kronId (Ag g) k ⟨b.val * r + s.val, kronId_block_idx_lt b s⟩ j))) =
              CRing.finSum (fun s : Fin r =>
                CRing.mul (T i ⟨bj.val * r + s.val, kronId_block_idx_lt bj s⟩) (Ag g s tj)) := by
            have hterm : ∀ b : Fin k,
                CRing.finSum (fun s : Fin r =>
                  CRing.mul (T i ⟨b.val * r + s.val, kronId_block_idx_lt b s⟩)
                            (Mat.kronId (Ag g) k ⟨b.val * r + s.val, kronId_block_idx_lt b s⟩ j)) =
                if b = bj then CRing.finSum (fun s : Fin r =>
                  CRing.mul (T i ⟨bj.val * r + s.val, kronId_block_idx_lt bj s⟩) (Ag g s tj)) else CRing.zero := by
              intro b
              by_cases hb : b = bj
              · subst hb; simp only [ite_true]
                apply CRing.finSum_congr; intro s
                rw [hjb, kronId_block_eval (by omega : 0 < r)]; simp only [ite_true]
              · simp only [hb, ite_false]
                exact (CRing.finSum_congr fun s => by
                  rw [hjb, kronId_block_eval (by omega : 0 < r)]; simp only [hb, ite_false, CRing.mul_zero]).trans CRing.finSum_zero
            rw [CRing.finSum_congr hterm, CRing.finSum_single]
          rw [hrhs_block]
          -- Now LHS is `∑_{s : Fin d} v(bj*d + s) * (P X_g Q)(s, tj)`, and terms with `s ≥ r` vanish by `hW_vanish`!
          have hsplit_d : ∀ (f : Fin d → K), (∀ s : Fin d, r ≤ s.val → f s = CRing.zero) →
              CRing.finSum f = CRing.finSum (fun s : Fin r => f ⟨s.val, Nat.lt_of_lt_of_le s.isLt hrd⟩) := by
            intro f hf
            have hcast : ∀ {m1 m2 : Nat} (h : m1 = m2) (u : Fin m1 → K),
                CRing.finSum u = CRing.finSum (fun s : Fin m2 => u ⟨s.val, h ▸ s.isLt⟩) := by
              intro m1 m2 h u; subst h; rfl
            rw [hcast (Nat.add_sub_of_le hrd).symm f, CRing.finSum_add_split]
            have htail0 : CRing.finSum (fun s : Fin (d - r) => f ⟨r + s.val, by omega⟩) = CRing.zero :=
              (CRing.finSum_congr fun s => hf ⟨r + s.val, by omega⟩ (Nat.le_add_right r s.val)).trans CRing.finSum_zero
            rw [htail0, CRing.add_zero]
          rw [hsplit_d _ (fun s hs => by rw [hW_vanish i bj s hs, CRing.zero_mul])]
          apply CRing.finSum_congr; intro s
          have hact_s : actIdx ⟨bj.val * r + s.val, kronId_block_idx_lt bj s⟩ =
              ⟨bj.val * d + s.val, kronId_block_idx_lt bj ⟨s.val, Nat.lt_of_lt_of_le s.isLt hrd⟩⟩ := by
            apply Fin.ext
            change ((bj.val * r + s.val) / r) * d + ((bj.val * r + s.val) % r) = bj.val * d + s.val
            have hdiv : (bj.val * r + s.val) / r = bj.val := by
              rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt s.isLt, Nat.add_zero]
            have hmod : (bj.val * r + s.val) % r = s.val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
            rw [hdiv, hmod]
          simp only [T, hact_s, Ag]; rfl
        -- Show rows of `T` are linearly independent!
        have hT_li : LinIndep (fun i : Fin (k * r) => T i) := by
          intro c hc
          -- First show `∑_i c i • (diffVec K (fIdx i) p0 * W) = 0` on ALL `Fin (k * d)` coordinates!
          have hallW : (fun col : Fin (k * d) =>
              CRing.finSum (fun i : Fin (k * r) => CRing.mul (c i) (rowVecMul (diffVec K (fIdx i) p0) W col))) =
              fun _ => CRing.zero := by
            funext col
            let b : Fin k := ⟨col.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq col.isLt (Nat.mul_comm k d))⟩
            let t : Fin d := ⟨col.val % d, Nat.mod_lt _ hd⟩
            have hcol : col = ⟨b.val * d + t.val, kronId_block_idx_lt b t⟩ :=
              Fin.ext (by change col.val = col.val / d * d + col.val % d; rw [Nat.mul_comm (col.val / d) d]; exact (Nat.div_add_mod col.val d).symm)
            rw [hcol]
            by_cases ht : t.val < r
            · let j : Fin (k * r) := ⟨b.val * r + t.val, kronId_block_idx_lt b ⟨t.val, ht⟩⟩
              have hact_j : actIdx j = ⟨b.val * d + t.val, kronId_block_idx_lt b t⟩ := by
                apply Fin.ext
                change ((b.val * r + t.val) / r) * d + ((b.val * r + t.val) % r) = b.val * d + t.val
                have hdiv : (b.val * r + t.val) / r = b.val := by
                  rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt ht, Nat.add_zero]
                have hmod : (b.val * r + t.val) % r = t.val := by
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
                rw [hdiv, hmod]
              rw [← hact_j]; exact hc j
            · exact (CRing.finSum_congr fun i => by
                rw [hW_vanish i b t (Nat.le_of_not_lt ht), CRing.mul_zero]).trans CRing.finSum_zero
          -- Multiply on right by `Winv` to get `∑_i c i • diffVec K (fIdx i) p0 = 0`!
          have hallD : (fun col : Fin (k * d) =>
              CRing.finSum (fun i : Fin (k * r) => CRing.mul (c i) (diffVec K (fIdx i) p0 col))) =
              fun _ => CRing.zero := by
            have hmul := congrArg (fun v => rowVecMul v Winv) hallW
            rw [rowVecMul_zero_left] at hmul
            rw [← hmul]; funext col
            symm
            change CRing.finSum (fun a : Fin (k * d) =>
                CRing.mul (CRing.finSum fun i : Fin (k * r) => CRing.mul (c i) (rowVecMul (diffVec K (fIdx i) p0) W a)) (Winv a col)) =
              CRing.finSum (fun i : Fin (k * r) => CRing.mul (c i) (diffVec K (fIdx i) p0 col))
            have h1 : ∀ a : Fin (k * d),
                CRing.mul (CRing.finSum fun i : Fin (k * r) => CRing.mul (c i) (rowVecMul (diffVec K (fIdx i) p0) W a)) (Winv a col) =
                CRing.finSum fun i : Fin (k * r) => CRing.mul (c i) (CRing.mul (rowVecMul (diffVec K (fIdx i) p0) W a) (Winv a col)) := by
              intro a; rw [CRing.finSum_mul_right]
              exact CRing.finSum_congr fun i => CRing.mul_assoc _ _ _
            rw [CRing.finSum_congr h1, CRing.finSum_comm]
            apply CRing.finSum_congr; intro i
            rw [← CRing.finSum_mul_left]
            congr 1
            exact congrFun (by rw [rowVecMul_assoc, hW_Winv, rowVecMul_id] : rowVecMul (rowVecMul (diffVec K (fIdx i) p0) W) Winv = diffVec K (fIdx i) p0) col
          -- Evaluate `∑_i c i • diffVec K (fIdx i) p0 = 0` to show `∀ i, c i = 0`!
          intro i
          -- Note: `∑_j c j * ([fIdx j = q] - [p0 = q]) = 0` for all `q ≥ 1`.
          -- Let `S0 = ∑_j c j`. If `p0 = 0`, then at `q = fIdx i ≥ 1` we get `c i = 0` directly!
          -- If `p0 ≥ 1`, then for `j` with `fIdx j = 0`, evaluating at `p0` gives `- S0 = 0` (so `S0 = 0`),
          -- and evaluating at `q = fIdx i ≥ 1` gives `c i - [p0 = fIdx i] * S0 = c i = 0`!
          have heval_pos : ∀ (q : Fin (k * d + 1)), 0 < q.val →
              CRing.sub (CRing.finSum (fun j : Fin (k * r) => CRing.mul (c j) (if fIdx j = q then CRing.one else CRing.zero)))
                        (CRing.mul (CRing.finSum c) (if p0 = q then CRing.one else CRing.zero)) = CRing.zero := by
            intro q hq
            let col : Fin (k * d) := ⟨q.val - 1, by have := q.isLt; omega⟩
            have hq_eq : q = col.succ := Fin.ext (by change q.val = (q.val - 1) + 1; omega)
            have hcol0 := congrFun hallD col
            simp only [diffVec, CRing.sub] at hcol0 ⊢
            rw [← hq_eq] at hcol0
            have h1 : ∀ j : Fin (k * r),
                CRing.mul (c j) (CRing.add (if fIdx j = q then CRing.one else CRing.zero)
                                           (CRing.neg (if p0 = q then CRing.one else CRing.zero))) =
                CRing.add (CRing.mul (c j) (if fIdx j = q then CRing.one else CRing.zero))
                          (CRing.neg (CRing.mul (c j) (if p0 = q then CRing.one else CRing.zero))) := by
              intro j; rw [CRing.left_distrib, mul_neg_right]
            rw [CRing.finSum_congr h1, CRing.finSum_add, finSum_neg', ← CRing.finSum_mul_right] at hcol0
            exact hcol0
          have hci_pos : ∀ j : Fin (k * r), 0 < (fIdx j).val → c j = CRing.zero := by
            intro j hj
            have h := heval_pos (fIdx j) hj
            have hne : p0 ≠ fIdx j := fun h' => hfIdx_ne_p0 j h'.symm
            simp only [hne, ite_false, CRing.mul_zero, CRing.sub, CRing.neg_zero, CRing.add_zero] at h
            have hterm : ∀ t : Fin (k * r),
                CRing.mul (c t) (if fIdx t = fIdx j then CRing.one else CRing.zero) =
                if t = j then c j else CRing.zero := by
              intro t; by_cases ht : t = j
              · subst ht; simp only [ite_true, CRing.mul_one]
              · have hne' : fIdx t ≠ fIdx j := fun h' => ht (hfIdx_inj t j h')
                simp only [ht, hne', ite_false, CRing.mul_zero]
            rw [CRing.finSum_congr hterm, CRing.finSum_single] at h
            exact h
          by_cases hi0 : 0 < (fIdx i).val
          · exact hci_pos i hi0
          · -- `fIdx i = 0`, so `p0 ≠ 0` (`0 < p0.val`)! Evaluate at `p0`: `0 - (∑ c) = 0`, and all other `c j = 0`!
            have hp0_pos : 0 < p0.val := by
              apply Nat.pos_of_ne_zero; intro hp0z
              exact hfIdx_ne_p0 i (Fin.ext (by omega))
            have hp0_eq := heval_pos p0 hp0_pos
            have hfirst0 : CRing.finSum (fun j : Fin (k * r) => CRing.mul (c j) (if fIdx j = p0 then CRing.one else CRing.zero)) = CRing.zero :=
              (CRing.finSum_congr fun j => by
                simp only [hfIdx_ne_p0 j, ite_false, CRing.mul_zero]).trans CRing.finSum_zero
            simp only [hfirst0, ite_true, CRing.mul_one, CRing.sub, CRing.zero_add] at hp0_eq
            have hsum0 : CRing.finSum c = CRing.zero := by
              have := congrArg CRing.neg hp0_eq; rw [CRing.neg_neg, CRing.neg_zero] at this; exact this
            have hother : ∀ j : Fin (k * r), c j = if j = i then c i else CRing.zero := by
              intro j; by_cases hj : j = i
              · subst hj; simp only [ite_true]
              · simp only [hj, ite_false]
                have hj_pos : 0 < (fIdx j).val := by
                  apply Nat.pos_of_ne_zero; intro hjz
                  exact hj (hfIdx_inj j i (Fin.ext (by omega)))
                exact hci_pos j hj_pos
            rw [CRing.finSum_congr hother, CRing.finSum_single] at hsum0
            exact hsum0
        -- Obtain `S = T⁻¹`, so `S * Mg * T = kronId (Ag g) k`, contradicting `no_int_similar_kronId_neg_one`!
        obtain ⟨S, hST, hTS⟩ := exists_inv_of_linIndep_rows T hT_li
        have hsim : Mat.mul S (Mat.mul Mg T) = Mat.kronId (Ag g) k := by
          rw [hMT_eq, ← Mat.mul_assoc, hST, Mat.id_mul]
        exact Mat.no_int_similar_kronId_neg_one (by omega) hk2 Mg S T (Ag g) hMg_int hMg_tr hST hsim
    · -- CASE A: `G_e` is NOT transitive on `Flist`!
      have hex_nt : ∃ x0 ∈ Flist, ∃ y0 ∈ Flist, ∀ g, G_e g → g x0 ≠ y0 := by
        apply Classical.byContradiction; intro hno
        apply htrans; intro x hx y hy
        exact Classical.byContradiction (fun h => hno ⟨x, hx, y, hy, fun g hg heq => h ⟨g, hg, heq⟩⟩)
      obtain ⟨x0, hx0_F, y0, hy0_F, hxy_no⟩ := hex_nt
      let inO1 : Fin (k * d + 1) → Prop := fun z => ∃ g, G_e g ∧ g x0 = z
      letI : DecidablePred inO1 := fun z => Classical.propDecidable _
      let O1 := Flist.filter (fun z => decide (inO1 z))
      let O2 := Flist.filter (fun z => !decide (inO1 z))
      have hx0_O1 : x0 ∈ O1 := List.mem_filter.mpr ⟨hx0_F, decide_eq_true ⟨e, he_G, (hF_mem_iff x0).mp hx0_F⟩⟩
      have hy0_O2 : y0 ∈ O2 := by
        refine List.mem_filter.mpr ⟨hy0_F, ?_⟩
        have hnot : ¬ inO1 y0 := fun ⟨g, hg, heq⟩ => hxy_no g hg heq
        simp only [hnot, decide_false, Bool.not_false]
      have hO1_pos : 0 < O1.length := List.length_pos_of_mem hx0_O1
      have hO2_pos : 0 < O2.length := List.length_pos_of_mem hy0_O2
      -- Define `χ : Fin (k * d + 1) → K`: `|O2|` on `O1`, `-|O1|` on `O2`, `0` off `Flist`
      let χ : Fin (k * d + 1) → K := fun q =>
        if q ∈ Flist then (if inO1 q then CRing.natCast O2.length else CRing.neg (CRing.natCast O1.length))
        else CRing.zero
      -- `∑_{q : Fin (k*d+1)} χ q = 0`!
      have hχ_sum : CRing.finSum χ = CRing.zero := by
        have hsum_filt : ∀ (m : Nat) (p : Fin m → Bool),
            CRing.finSum (R := K) (fun i : Fin m => if p i then CRing.one else CRing.zero) =
              CRing.natCast ((allFin m).filter p).length := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro p; rw [finSum_succ']
            simp only [allFin, List.filter_append, List.length_append, List.filter_map, List.length_map,
                       List.filter_cons, List.filter_nil]
            have hcomp : (p ∘ Fin.castSucc) = fun i : Fin m => p i.castSucc := rfl
            rw [hcomp]
            cases hp : p (Fin.last m)
            · simp only [Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero, CRing.add_zero]
              exact ih _
            · simp only [ite_true, List.length_cons, List.length_nil]
              rw [ih _, CRing.natCast]
        have hχ_split : ∀ q : Fin (k * d + 1),
            χ q = CRing.add
              (CRing.mul (CRing.natCast O2.length) (if decide (q ∈ Flist ∧ inO1 q) then CRing.one else CRing.zero))
              (CRing.neg (CRing.mul (CRing.natCast O1.length) (if decide (q ∈ Flist ∧ ¬ inO1 q) then CRing.one else CRing.zero))) := by
          intro q; simp only [χ]
          by_cases hqF : q ∈ Flist
          · by_cases hq1 : inO1 q
            · simp only [hqF, hq1, and_self, not_true_eq_false, and_false, decide_true, decide_false,
                         Bool.false_eq_true, ite_true, ite_false, CRing.mul_one, CRing.mul_zero,
                         CRing.neg_zero, CRing.add_zero]
            · simp only [hqF, hq1, and_false, not_false_eq_true, and_self, decide_true, decide_false,
                         Bool.false_eq_true, ite_true, ite_false, CRing.mul_one, CRing.mul_zero, CRing.zero_add]
          · simp only [hqF, false_and, decide_false, Bool.false_eq_true, ite_false,
                       CRing.mul_zero, CRing.neg_zero, CRing.add_zero]
        rw [CRing.finSum_congr hχ_split, CRing.finSum_add, finSum_neg',
            ← CRing.finSum_mul_left, ← CRing.finSum_mul_left, hsum_filt, hsum_filt]
        have hlen1 : ((allFin (k * d + 1)).filter (fun q => decide (q ∈ Flist ∧ inO1 q))).length = O1.length := by
          have heq : (allFin (k * d + 1)).filter (fun q => decide (q ∈ Flist ∧ inO1 q)) = O1 := by
            simp only [O1, Flist, List.filter_filter]
            congr 1; funext q
            by_cases h1 : e q = q <;> by_cases h2 : inO1 q <;>
              simp [h1, h2, List.mem_filter, mem_allFin]
          rw [heq]
        have hlen2 : ((allFin (k * d + 1)).filter (fun q => decide (q ∈ Flist ∧ ¬ inO1 q))).length = O2.length := by
          have heq : (allFin (k * d + 1)).filter (fun q => decide (q ∈ Flist ∧ ¬ inO1 q)) = O2 := by
            simp only [O2, Flist, List.filter_filter]
            congr 1; funext q
            by_cases h1 : e q = q <;> by_cases h2 : inO1 q <;>
              simp [h1, h2, List.mem_filter, mem_allFin]
          rw [heq]
        rw [hlen1, hlen2, CRing.mul_comm (CRing.natCast O1.length), CRing.add_right_neg]
      -- Define `w : Fin (k * d) → K` by `w i = χ i.succ`
      let w : Fin (k * d) → K := fun i => χ i.succ
      -- `w ≠ 0` (at least one of `x0 ≠ y0` is nonzero, and `χ` is nonzero at both `x0` and `y0`!)
      have hw_nz : ∃ i0 : Fin (k * d), w i0 ≠ CRing.zero := by
        have hnat_nz : ∀ m : Nat, 0 < m → CRing.natCast (R := K) m ≠ CRing.zero := by
          intro m hm
          have hrec : ∀ k : Nat, CRing.natCast (R := K) k = Nat.rec (motive := fun _ => K) CRing.zero (fun _ acc => CRing.add acc CRing.one) k := by
            intro k; induction k with
            | zero => rfl
            | succ k ih => exact congrArg (fun x => CRing.add x CRing.one) ih
          rw [hrec m]; exact Field0.char_zero m (by omega)
        have hχx0 : χ x0 ≠ CRing.zero := by
          have hx1 : inO1 x0 := ⟨e, he_G, (hF_mem_iff x0).mp hx0_F⟩
          simp only [χ, hx0_F, hx1, ite_true]
          exact hnat_nz O2.length hO2_pos
        have hχy0 : χ y0 ≠ CRing.zero := by
          have hy1 : ¬ inO1 y0 := fun ⟨g, hg, heq⟩ => hxy_no g hg heq
          simp only [χ, hy0_F, hy1, ite_true, ite_false]
          intro hneg0
          have h0 : CRing.natCast (R := K) O1.length = CRing.zero := by
            have := congrArg CRing.neg hneg0; rw [CRing.neg_neg, CRing.neg_zero] at this; exact this
          exact hnat_nz O1.length hO1_pos h0
        by_cases hx0z : x0.val = 0
        · have hy0_ne : y0.val ≠ 0 := by
            intro hy0z
            have heq : x0 = y0 := Fin.ext (by omega)
            exact hxy_no e he_G (((hF_mem_iff x0).mp hx0_F).trans heq)
          let i0 : Fin (k * d) := ⟨y0.val - 1, by have := y0.isLt; omega⟩
          have hy_eq : i0.succ = y0 := Fin.ext (by change (y0.val - 1) + 1 = y0.val; omega)
          exact ⟨i0, by simp only [w, hy_eq]; exact hχy0⟩
        · let i0 : Fin (k * d) := ⟨x0.val - 1, by have := x0.isLt; omega⟩
          have hx_eq : i0.succ = x0 := Fin.ext (by change (x0.val - 1) + 1 = x0.val; omega)
          exact ⟨i0, by simp only [w, hx_eq]; exact hχx0⟩
      -- For every `g ∈ G_e`, `rowVecMul w (augMat K g) = w`!
      have hw_fix : ∀ g, G_e g → rowVecMul w (augMat K g) = w := by
        intro g hg
        obtain ⟨gi, hgi_K, hgi_nr, hgi_l, hgi_r, hggi, hgig⟩ := hG_inv g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
        have hgi_G : G_e gi := ⟨hgi_K, hgi_nr, hgi_l, hgi_r⟩
        funext j
        -- Rewrite `∑_{i : Fin (k*d)} χ(i.succ) * ([g(i.succ) = j.succ] - [g 0 = j.succ])`
        -- as `∑_{q : Fin (k*d+1)} χ(q) * [g q = j.succ] - (∑_q χ q) * [g 0 = j.succ]`!
        have hsum_split : ∀ (f : Fin (k * d + 1) → K),
            CRing.finSum f = CRing.add (f ⟨0, Nat.zero_lt_succ _⟩) (CRing.finSum fun i : Fin (k * d) => f i.succ) := by
          intro f
          have hgen : ∀ (m : Nat) (u : Fin (m + 1) → K),
              CRing.finSum u = CRing.add (u ⟨0, Nat.zero_lt_succ _⟩) (CRing.finSum fun i : Fin m => u i.succ) := by
            intro m; induction m with
            | zero => intro u; simp only [CRing.finSum, CRing.zero_add, CRing.add_zero]; rfl
            | succ m ihm =>
              intro u
              conv => lhs; rw [finSum_succ']
              rw [ihm (fun i : Fin (m + 1) => u i.castSucc), CRing.add_assoc]
              conv => rhs; rw [finSum_succ']
              rfl
          exact hgen (k * d) f
        simp only [rowVecMul, augMat, diffVec, CRing.sub, w]
        have h1 : ∀ i : Fin (k * d),
            CRing.mul (χ i.succ) (CRing.add (if g i.succ = j.succ then CRing.one else CRing.zero)
                                            (CRing.neg (if g ⟨0, Nat.zero_lt_succ _⟩ = j.succ then CRing.one else CRing.zero))) =
            CRing.add (CRing.mul (χ i.succ) (if g i.succ = j.succ then CRing.one else CRing.zero))
                      (CRing.neg (CRing.mul (χ i.succ) (if g ⟨0, Nat.zero_lt_succ _⟩ = j.succ then CRing.one else CRing.zero))) := by
          intro i; rw [CRing.left_distrib, mul_neg_right]
        rw [CRing.finSum_congr h1, CRing.finSum_add, finSum_neg', ← CRing.finSum_mul_right]
        have hsum_succ : CRing.finSum (fun i : Fin (k * d) => χ i.succ) = CRing.neg (χ ⟨0, Nat.zero_lt_succ _⟩) := by
          have hs := hsum_split χ
          rw [hχ_sum] at hs
          have := congrArg (fun x => CRing.add (CRing.neg (χ ⟨0, Nat.zero_lt_succ _⟩)) x) hs
          rw [CRing.add_zero, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add] at this
          exact this.symm
        rw [hsum_succ, CRing.neg_mul, CRing.neg_neg, CRing.add_comm]
        rw [← hsum_split (fun q => CRing.mul (χ q) (if g q = j.succ then CRing.one else CRing.zero))]
        -- Now evaluate `∑_{q : Fin (k*d+1)} χ(q) * [g q = j.succ]`!
        by_cases hjF : j.succ ∈ Flist
        · let q0 := gi j.succ
          have hq0_F : q0 ∈ Flist := by
            rw [hF_mem_iff]; exact congrFun hgi_r j.succ
          have hgq0 : g q0 = j.succ := by
            have h1 : g (gi j.succ) = e j.succ := congrFun hgig j.succ
            rw [h1, (hF_mem_iff _).mp hjF]
          have hterm : ∀ q : Fin (k * d + 1),
              CRing.mul (χ q) (if g q = j.succ then CRing.one else CRing.zero) =
              if q = q0 then χ q0 else CRing.zero := by
            intro q
            by_cases hq : q = q0
            · subst hq; simp only [hgq0, ite_true, CRing.mul_one]
            · simp only [hq, ite_false]
              by_cases hqF : q ∈ Flist
              · have hne : g q ≠ j.succ := by
                  intro hgq
                  apply hq
                  have h1 : gi (g q) = e q := congrFun hggi q
                  rw [hgq, (hF_mem_iff q).mp hqF] at h1
                  exact h1.symm
                simp only [hne, ite_false, CRing.mul_zero]
              · simp only [χ, hqF, ite_false, CRing.zero_mul]
          rw [CRing.finSum_congr hterm, CRing.finSum_single]
          -- `χ q0 = χ j.succ` since `q0 = gi j.succ` is in the same `G_e`-orbit!
          have horb_iff : inO1 q0 ↔ inO1 j.succ := by
            constructor
            · rintro ⟨h0, hh0, hh0x⟩
              refine ⟨comp h0 g, ⟨hK_min.1.1.mul_right h0 g hh0.1 (hK_min.1.1.inMonoid g hg.1),
                hG_closed h0 g hh0.1 hh0.2.1 hh0.2.2.1 hh0.2.2.2 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2,
                by change comp (comp e h0) g = comp h0 g; rw [hh0.2.2.1],
                by change comp h0 (comp g e) = comp h0 g; rw [hg.2.2.2]⟩, ?_⟩
              show g (h0 x0) = j.succ; rw [hh0x, hgq0]
            · rintro ⟨h0, hh0, hh0x⟩
              refine ⟨comp h0 gi, ⟨hK_min.1.1.mul_right h0 gi hh0.1 (hK_min.1.1.inMonoid gi hgi_K),
                hG_closed h0 gi hh0.1 hh0.2.1 hh0.2.2.1 hh0.2.2.2 hgi_K hgi_nr hgi_l hgi_r,
                by change comp (comp e h0) gi = comp h0 gi; rw [hh0.2.2.1],
                by change comp h0 (comp gi e) = comp h0 gi; rw [hgi_r]⟩, ?_⟩
              show gi (h0 x0) = q0; rw [hh0x]
          simp only [χ, hq0_F, hjF, ite_true]
          by_cases h1 : inO1 q0
          · simp only [h1, horb_iff.mp h1, ite_true]
          · have h2 : ¬ inO1 j.succ := fun h => h1 (horb_iff.mpr h)
            simp only [h1, h2, ite_false]
        · -- `j.succ ∉ Flist`: for all `q ∈ Flist`, `g q ∈ Flist`, so `g q ≠ j.succ`; and for `q ∉ Flist`, `χ q = 0`!
          simp only [χ, hjF, ite_false]
          exact (CRing.finSum_congr fun q => by
            by_cases hqF : q ∈ Flist
            · have hgqF : g q ∈ Flist := by rw [hF_mem_iff]; exact congrFun hg.2.2.2 q
              have hne : g q ≠ j.succ := fun h => hjF (h ▸ hgqF)
              simp only [hne, ite_false, CRing.mul_zero]
            · simp only [χ, hqF, ite_false, CRing.zero_mul]).trans CRing.finSum_zero
      -- Transform `w` to `y = rowVecMul w W`: `y ≠ 0` and `y * kronId (P X_g Q) k = y` for all `g ∈ G_e`!
      let y := rowVecMul w W
      have hy_nz : ∃ idx : Fin (k * d), y idx ≠ CRing.zero := by
        apply Classical.byContradiction; intro hno
        have hy0 : y = fun _ => CRing.zero := funext fun idx => Classical.byContradiction (fun h => hno ⟨idx, h⟩)
        have hw0 : w = fun _ => CRing.zero := by
          have := congrArg (fun v => rowVecMul v Winv) hy0
          rw [rowVecMul_zero_left] at this
          dsimp [y] at this; rw [rowVecMul_assoc, hW_Winv, rowVecMul_id] at this; exact this
        obtain ⟨i0, hi0⟩ := hw_nz
        exact hi0 (congrFun hw0 i0)
      have hy_fix : ∀ g, G_e g → rowVecMul y (Mat.kronId (Mat.mul (Mat.mul P (H.X g)) Q) k) = y := by
        intro g hg
        dsimp [y]
        rw [rowVecMul_assoc, ← hW_conj g (hK_min.1.1.inMonoid g hg.1), ← rowVecMul_assoc, hw_fix g hg]
      obtain ⟨idx0, hidx0⟩ := hy_nz
      let b0 : Fin k := ⟨idx0.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx0.isLt (Nat.mul_comm k d))⟩
      let t0 : Fin d := ⟨idx0.val % d, Nat.mod_lt _ hd⟩
      have hidx0_eq : idx0 = ⟨b0.val * d + t0.val, kronId_block_idx_lt b0 t0⟩ :=
        Fin.ext (by change idx0.val = idx0.val / d * d + idx0.val % d; rw [Nat.mul_comm (idx0.val / d) d]; exact (Nat.div_add_mod idx0.val d).symm)
      -- Since `y` is fixed by `kronId (diagId d r) k`, `t0.val < r`!
      have ht0_lt : t0.val < r := by
        apply Classical.byContradiction; intro hge
        have h0 := congrFun (hy_fix e he_G) ⟨b0.val * d + t0.val, kronId_block_idx_lt b0 t0⟩
        rw [hPE0Q, rowVecMul_kronId hd] at h0
        have hsum0 : CRing.finSum (fun s : Fin d =>
            CRing.mul (y ⟨b0.val * d + s.val, kronId_block_idx_lt b0 s⟩) (diagId d r s t0)) = CRing.zero :=
          (CRing.finSum_congr fun s => by rw [diagId_zero_of_ge s t0 (Nat.le_of_not_lt hge), CRing.mul_zero]).trans CRing.finSum_zero
        rw [hsum0, ← hidx0_eq] at h0
        exact hidx0 h0.symm
      -- Restrict block `b0` of `y` to `u : Fin r → K`: `u ≠ 0` and `rowVecMul u (Ag g) = u` for all `g ∈ G_e`!
      let u : Fin r → K := fun s => y ⟨b0.val * d + s.val, kronId_block_idx_lt b0 ⟨s.val, Nat.lt_of_lt_of_le s.isLt hrd⟩⟩
      let s0 : Fin r := ⟨t0.val, ht0_lt⟩
      have hu_s0 : u s0 ≠ CRing.zero := by
        have : u s0 = y idx0 := by rw [hidx0_eq]
        rw [this]; exact hidx0
      have hu_fix : ∀ g, G_e g → rowVecMul u (Ag g) = u := by
        intro g hg; funext s
        let sd : Fin d := ⟨s.val, Nat.lt_of_lt_of_le s.isLt hrd⟩
        have h1 := congrFun (hy_fix g hg) ⟨b0.val * d + sd.val, kronId_block_idx_lt b0 sd⟩
        rw [rowVecMul_kronId hd y _ b0 sd] at h1
        change rowVecMul u (Ag g) s = y ⟨b0.val * d + sd.val, kronId_block_idx_lt b0 sd⟩
        rw [← h1]
        have hsplit_d : ∀ (f : Fin d → K), (∀ t : Fin d, r ≤ t.val → f t = CRing.zero) →
            CRing.finSum f = CRing.finSum (fun t : Fin r => f ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrd⟩) := by
          intro f hf
          have hcast : ∀ {m1 m2 : Nat} (h : m1 = m2) (v : Fin m1 → K),
              CRing.finSum v = CRing.finSum (fun t : Fin m2 => v ⟨t.val, h ▸ t.isLt⟩) := by
            intro m1 m2 h v; subst h; rfl
          rw [hcast (Nat.add_sub_of_le hrd).symm f, CRing.finSum_add_split]
          have htail0 : CRing.finSum (fun t : Fin (d - r) => f ⟨r + t.val, by omega⟩) = CRing.zero :=
            (CRing.finSum_congr fun t => hf ⟨r + t.val, by omega⟩ (Nat.le_add_right r t.val)).trans CRing.finSum_zero
          rw [htail0, CRing.add_zero]
        symm
        exact hsplit_d _ (fun t ht => by
          rw [hPXgQ_zero g hg t ⟨s.val, Nat.lt_of_lt_of_le s.isLt hrd⟩ (Or.inl ht), CRing.mul_zero])
      -- Since `2 ≤ r`, pick `s1 : Fin r` with `s1 ≠ s0`, and take `M = Mat.unit r s0 s1`!
      let s1 : Fin r := if s0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hs1_ne : s1 ≠ s0 := by
        by_cases h0 : s0.val = 0
        · simp only [s1, h0, ite_true]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        · simp only [s1, h0, ite_false]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      obtain ⟨L, hL_G, hL_eq⟩ := hspan_G (Mat.unit r s0 s1)
      -- By linearity, `rowVecMul u (matLinComb L Ag) = (∑ p.1) • u`!
      have hlin_u : ∀ (Ls : List (K × (Fin (k * d + 1) → Fin (k * d + 1)))),
          (∀ p ∈ Ls, G_e p.2) →
          ∃ lam : K, rowVecMul u (matLinComb Ls Ag) = fun s => CRing.mul lam (u s) := by
        intro Ls; induction Ls with
        | nil =>
          intro _; refine ⟨CRing.zero, ?_⟩
          funext s; simp only [matLinComb, List.foldl_nil, rowVecMul, Mat.zero, CRing.zero_mul]
          exact (CRing.finSum_congr fun _ => CRing.mul_zero _).trans CRing.finSum_zero
        | cons p tl ih =>
          intro hmem
          obtain ⟨lam, hlam⟩ := ih (fun q hq => hmem q (List.mem_cons_of_mem p hq))
          refine ⟨CRing.add p.1 lam, ?_⟩
          rw [matLinComb_cons, rowVecMul_add_right, rowVecMul_scale_right,
              hu_fix p.2 (hmem p (List.mem_cons_self ..)), hlam]
          funext s; exact (CRing.right_distrib p.1 lam (u s)).symm
      obtain ⟨lam, hlam⟩ := hlin_u L hL_G
      rw [hL_eq] at hlam
      -- Evaluate at `s0`: `0 = lam * u s0` => `lam = 0`!
      have heval_s0 := congrFun hlam s0
      have hlhs_s0 : rowVecMul u (Mat.unit r s0 s1) s0 = CRing.zero := by
        simp only [rowVecMul, Mat.unit]
        exact (CRing.finSum_congr fun s => by
          have hne : ¬ (s = s0 ∧ s0 = s1) := fun h => hs1_ne h.2.symm
          simp only [hne, ite_false, CRing.mul_zero]).trans CRing.finSum_zero
      rw [hlhs_s0] at heval_s0
      have hlam0 : lam = CRing.zero := by
        have hmul := congrArg (fun x => CRing.mul x (Field0.inv (u s0))) heval_s0.symm
        rw [CRing.zero_mul, CRing.mul_assoc, Field0.mul_inv_cancel _ hu_s0, CRing.mul_one] at hmul
        exact hmul
      -- Evaluate at `s1`: `u s0 = lam * u s1 = 0`, contradicting `hu_s0`!
      have heval_s1 := congrFun hlam s1
      rw [hlam0, CRing.zero_mul] at heval_s1
      have hlhs_s1 : rowVecMul u (Mat.unit r s0 s1) s1 = u s0 := by
        simp only [rowVecMul, Mat.unit, and_true]
        have hterm : ∀ s : Fin r,
            CRing.mul (u s) (if s = s0 then CRing.one else CRing.zero) =
            if s = s0 then u s0 else CRing.zero := by
          intro s; by_cases hs : s = s0
          · subst hs; simp only [ite_true, CRing.mul_one]
          · simp only [hs, ite_false, CRing.mul_zero]
        rw [CRing.finSum_congr hterm, CRing.finSum_single]
      rw [hlhs_s1] at heval_s1
      exact hu_s0 heval_s1
  -- Step 6: Now `r = 1` and `2 ≤ k`, so `Flist.length = k + 1 ≥ 3`!
  -- Extract 3 distinct fixed points `p0, p1, p2 ∈ Flist` and build two nontrivial congruences `θ1, θ2` with `θ1 ∩ θ2 = Δ`!
  have hF_ge3 : 3 ≤ Flist.length := by rw [hF_len, hr_eq_1, Nat.mul_one]; omega
  cases hFl_eq : Flist with
  | nil => rw [hFl_eq] at hF_ge3; simp at hF_ge3
  | cons p0 rest1 =>
    cases rest1 with
    | nil => rw [hFl_eq] at hF_ge3; simp at hF_ge3
    | cons p1 rest2 =>
      cases rest2 with
      | nil => rw [hFl_eq] at hF_ge3; simp at hF_ge3
      | cons p2 rest3 =>
        have hnd3 : (p0 :: p1 :: p2 :: rest3).Nodup := hFl_eq ▸ hF_nodup
        obtain ⟨hp0_not, hnd2⟩ := List.nodup_cons.mp hnd3
        obtain ⟨hp1_not, _⟩ := List.nodup_cons.mp hnd2
        have hp10 : p1 ≠ p0 := fun h => hp0_not (h ▸ List.mem_cons_self ..)
        have hp20 : p2 ≠ p0 := fun h => hp0_not (List.mem_cons_of_mem p1 (h ▸ List.mem_cons_self ..))
        have hp21 : p2 ≠ p1 := fun h => hp1_not (h ▸ List.mem_cons_self ..)
        have hp0_fix : e p0 = p0 := (hF_mem_iff p0).mp (by rw [hFl_eq]; exact List.mem_cons_self ..)
        have hp1_fix : e p1 = p1 := (hF_mem_iff p1).mp (by rw [hFl_eq]; exact List.mem_cons_of_mem p0 (List.mem_cons_self ..))
        have hp2_fix : e p2 = p2 := (hF_mem_iff p2).mp (by rw [hFl_eq]; exact List.mem_cons_of_mem p0 (List.mem_cons_of_mem p1 (List.mem_cons_self ..)))
        -- For any `p ∈ {p1, p2}`, `rowVecMul (diffVec K p p0) W` is supported ONLY on `(b, 0)`!
        have hsupp0 : ∀ p : Fin (k * d + 1), e p = p → ∀ (b : Fin k) (j : Fin d), j.val ≠ 0 →
            rowVecMul (diffVec K p p0) W ⟨b.val * d + j.val, kronId_block_idx_lt b j⟩ = CRing.zero := by
          intro p hp b j hj0
          have h1 : rowVecMul (diffVec K p p0) W =
              rowVecMul (rowVecMul (diffVec K p p0) W) (Mat.kronId (diagId d r) k) := by
            conv => rhs; rw [rowVecMul_assoc, ← hPE0Q, ← hW_conj e he_mon, ← rowVecMul_assoc,
                             diffVec_mul_augMat, hp, hp0_fix]
          rw [congrFun h1 ⟨b.val * d + j.val, kronId_block_idx_lt b j⟩, rowVecMul_kronId hd]
          exact (CRing.finSum_congr fun s => by rw [diagId_zero_of_ge s j (by omega), CRing.mul_zero]).trans CRing.finSum_zero
        let v1 : Fin k → K := fun b => rowVecMul (diffVec K p1 p0) W ⟨b.val * d + 0, kronId_block_idx_lt b ⟨0, hd⟩⟩
        let v2 : Fin k → K := fun b => rowVecMul (diffVec K p2 p0) W ⟨b.val * d + 0, kronId_block_idx_lt b ⟨0, hd⟩⟩
        -- `v1, v2` are linearly independent!
        have hv_li : ∀ c1 c2 : K,
            (∀ b : Fin k, CRing.add (CRing.mul c1 (v1 b)) (CRing.mul c2 (v2 b)) = CRing.zero) →
            c1 = CRing.zero ∧ c2 = CRing.zero := by
          intro c1 c2 hcomb
          -- First show `c1 • (diffVec K p1 p0 * W) + c2 • (diffVec K p2 p0 * W) = 0` on all `Fin (k * d)`!
          have hallW : (fun col : Fin (k * d) =>
              CRing.add (CRing.mul c1 (rowVecMul (diffVec K p1 p0) W col))
                        (CRing.mul c2 (rowVecMul (diffVec K p2 p0) W col))) = fun _ => CRing.zero := by
            funext col
            let b : Fin k := ⟨col.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq col.isLt (Nat.mul_comm k d))⟩
            let j : Fin d := ⟨col.val % d, Nat.mod_lt _ hd⟩
            have hcol : col = ⟨b.val * d + j.val, kronId_block_idx_lt b j⟩ :=
              Fin.ext (by change col.val = col.val / d * d + col.val % d; rw [Nat.mul_comm (col.val / d) d]; exact (Nat.div_add_mod col.val d).symm)
            rw [hcol]
            by_cases hj0 : j.val = 0
            · have hj_eq : j = ⟨0, hd⟩ := Fin.ext hj0
              rw [hj_eq]; exact hcomb b
            · rw [hsupp0 p1 hp1_fix b j hj0, hsupp0 p2 hp2_fix b j hj0, CRing.mul_zero, CRing.mul_zero, CRing.add_zero]
          -- Multiply on right by `Winv` to get `c1 • diffVec K p1 p0 + c2 • diffVec K p2 p0 = 0`!
          have hallD : (fun col : Fin (k * d) =>
              CRing.add (CRing.mul c1 (diffVec K p1 p0 col))
                        (CRing.mul c2 (diffVec K p2 p0 col))) = fun _ => CRing.zero := by
            have hmul := congrArg (fun v => rowVecMul v Winv) hallW
            rw [rowVecMul_zero_left, rowVecMul_add_left, rowVecMul_scale_left, rowVecMul_scale_left,
                rowVecMul_assoc, rowVecMul_assoc, hW_Winv, rowVecMul_id, rowVecMul_id] at hmul
            exact hmul
          -- Evaluate `c1 • (δ_p1 - δ_p0) + c2 • (δ_p2 - δ_p0) = 0` at `p0, p1, p2`!
          have heval : ∀ q : Fin (k * d + 1), 0 < q.val →
              CRing.add (CRing.mul c1 (CRing.sub (if p1 = q then CRing.one else CRing.zero) (if p0 = q then CRing.one else CRing.zero)))
                        (CRing.mul c2 (CRing.sub (if p2 = q then CRing.one else CRing.zero) (if p0 = q then CRing.one else CRing.zero))) =
              CRing.zero := by
            intro q hq
            let col : Fin (k * d) := ⟨q.val - 1, by have := q.isLt; omega⟩
            have hq_eq : q = col.succ := Fin.ext (by change q.val = (q.val - 1) + 1; omega)
            have h0 := congrFun hallD col
            simp only [diffVec] at h0; rw [← hq_eq] at h0; exact h0
          have hc1_of_pos : 0 < p1.val → c1 = CRing.zero := by
            intro hpos
            have h := heval p1 hpos
            simp only [ite_true, hp10.symm, hp21, ite_false, CRing.sub, CRing.neg_zero, CRing.add_zero,
                       CRing.mul_one, CRing.mul_zero] at h
            exact h
          have hc2_of_pos : 0 < p2.val → c2 = CRing.zero := by
            intro hpos
            have h := heval p2 hpos
            simp only [ite_true, hp20.symm, hp21.symm, ite_false, CRing.sub, CRing.neg_zero, CRing.add_zero,
                       CRing.mul_one, CRing.mul_zero, CRing.zero_add] at h
            exact h
          by_cases h1 : 0 < p1.val
          · have hc1 : c1 = CRing.zero := hc1_of_pos h1
            by_cases h2 : 0 < p2.val
            · exact ⟨hc1, hc2_of_pos h2⟩
            · -- `p2 = 0`, so `p0 ≠ 0`! Evaluate at `p0`: `-(c1 + c2) = 0` => `c2 = 0`!
              have hp0_pos : 0 < p0.val := Nat.pos_of_ne_zero (fun hz => hp20 (Fin.ext (by omega)))
              have h := heval p0 hp0_pos
              simp only [hc1, CRing.zero_mul, CRing.zero_add, hp20, ite_true, ite_false,
                         CRing.sub, CRing.mul_one] at h
              have hc2 : c2 = CRing.zero := by
                have := congrArg CRing.neg h
                rw [mul_neg_right, CRing.mul_one, CRing.neg_neg, CRing.neg_zero] at this
                exact this
              exact ⟨hc1, hc2⟩
          · -- `p1 = 0`, so `p2 ≠ 0` and `p0 ≠ 0`!
            have hp2_pos : 0 < p2.val := Nat.pos_of_ne_zero (fun hz => hp21 (Fin.ext (by omega)))
            have hc2 : c2 = CRing.zero := hc2_of_pos hp2_pos
            have hp0_pos : 0 < p0.val := Nat.pos_of_ne_zero (fun hz => hp10 (Fin.ext (by omega)))
            have h := heval p0 hp0_pos
            simp only [hc2, CRing.zero_mul, CRing.add_zero, hp10, ite_true, ite_false,
                       CRing.sub, CRing.zero_add] at h
            have hc1 : c1 = CRing.zero := by
              have := congrArg CRing.neg h
              rw [mul_neg_right, CRing.mul_one, CRing.neg_neg, CRing.neg_zero] at this
              exact this
            exact ⟨hc1, hc2⟩
        -- Define congruences `θ1, θ2` from `v1, v2`!
        let makeTheta (v : Fin k → K) : Fin (k * d + 1) → Fin (k * d + 1) → Prop :=
          fun x y => ∃ u : Fin d → K, ∀ (b : Fin k) (j : Fin d),
            rowVecMul (diffVec K x y) W ⟨b.val * d + j.val, kronId_block_idx_lt b j⟩ = CRing.mul (v b) (u j)
        have hcong : ∀ v : Fin k → K, A.IsCongruence (makeTheta v) := by
          intro v; refine ⟨?_, ?_, ?_, ?_⟩
          · intro x; refine ⟨fun _ => CRing.zero, fun b j => ?_⟩
            have h0 : diffVec K x x = fun _ => CRing.zero := (diffVec_eq_zero_iff x x).mpr rfl
            rw [h0, rowVecMul_zero_left, CRing.mul_zero]
          · intro x y ⟨u, hu⟩
            refine ⟨fun j => CRing.neg (u j), fun b j => ?_⟩
            have hneg : diffVec K y x = fun i => CRing.mul (CRing.neg CRing.one) (diffVec K x y i) := by
              funext i; simp only [diffVec, CRing.sub, CRing.neg_one_mul, CRing.neg_add, CRing.neg_neg, CRing.add_comm]
            rw [hneg, congrFun (rowVecMul_scale_left _ _ W) _, hu b j, CRing.neg_one_mul, mul_neg_right]
          · intro x y z ⟨u1, hu1⟩ ⟨u2, hu2⟩
            refine ⟨fun j => CRing.add (u1 j) (u2 j), fun b j => ?_⟩
            have hadd : diffVec K x z = fun i => CRing.add (diffVec K x y i) (diffVec K y z i) := by
              funext i; simp only [diffVec, CRing.sub]
              let ax : K := if x = i.succ then CRing.one else CRing.zero
              let ay : K := if y = i.succ then CRing.one else CRing.zero
              let az : K := if z = i.succ then CRing.one else CRing.zero
              change CRing.add ax (CRing.neg az) = CRing.add (CRing.add ax (CRing.neg ay)) (CRing.add ay (CRing.neg az))
              symm
              calc CRing.add (CRing.add ax (CRing.neg ay)) (CRing.add ay (CRing.neg az))
                  = CRing.add ax (CRing.add (CRing.add (CRing.neg ay) ay) (CRing.neg az)) := by
                    rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg ay)]
                _ = CRing.add ax (CRing.neg az) := by rw [CRing.add_left_neg, CRing.zero_add]
            rw [hadd, congrFun (rowVecMul_add_left _ _ W) _, hu1 b j, hu2 b j, CRing.left_distrib]
          · intro a x y ⟨u, hu⟩
            let M := Mat.mul (Mat.mul P (H.X (A.step a))) Q
            refine ⟨rowVecMul u M, fun b j => ?_⟩
            have ha_mon : A.InMonoid (A.step a) := ⟨[a], fun _ => rfl⟩
            have h1 : rowVecMul (diffVec K (A.step a x) (A.step a y)) W =
                rowVecMul (rowVecMul (diffVec K x y) W) (Mat.kronId M k) := by
              conv => rhs; rw [rowVecMul_assoc]
              dsimp only [M]
              rw [← hW_conj (A.step a) ha_mon]
              conv => rhs; rw [← rowVecMul_assoc, diffVec_mul_augMat]
            rw [congrFun h1 ⟨b.val * d + j.val, kronId_block_idx_lt b j⟩, rowVecMul_kronId hd]
            change CRing.finSum (fun i : Fin d => CRing.mul (rowVecMul (diffVec K x y) W ⟨b.val * d + i.val, kronId_block_idx_lt b i⟩) (M i j)) =
              CRing.mul (v b) (CRing.finSum (fun i : Fin d => CRing.mul (u i) (M i j)))
            rw [CRing.finSum_mul_left]
            exact CRing.finSum_congr fun i => by rw [hu b i, CRing.mul_assoc]
        have hnt1 : ¬ IsTrivialCong (makeTheta v1) := by
          intro htriv
          have hrel : makeTheta v1 p1 p0 := by
            refine ⟨fun j => if j.val = 0 then CRing.one else CRing.zero, fun b j => ?_⟩
            by_cases hj0 : j.val = 0
            · have hj : j = ⟨0, hd⟩ := Fin.ext hj0
              rw [hj]; simp only [ite_true, CRing.mul_one]; rfl
            · simp only [hj0, ite_false, CRing.mul_zero]; exact hsupp0 p1 hp1_fix b j hj0
          exact hp10 ((htriv p1 p0).mp hrel)
        have hnt2 : ¬ IsTrivialCong (makeTheta v2) := by
          intro htriv
          have hrel : makeTheta v2 p2 p0 := by
            refine ⟨fun j => if j.val = 0 then CRing.one else CRing.zero, fun b j => ?_⟩
            by_cases hj0 : j.val = 0
            · have hj : j = ⟨0, hd⟩ := Fin.ext hj0
              rw [hj]; simp only [ite_true, CRing.mul_one]; rfl
            · simp only [hj0, ite_false, CRing.mul_zero]; exact hsupp0 p2 hp2_fix b j hj0
          exact hp20 ((htriv p2 p0).mp hrel)
        have hinter : ∀ x y, makeTheta v1 x y → makeTheta v2 x y → x = y := by
          intro x y ⟨u1, hu1⟩ ⟨u2, hu2⟩
          have hu1_0 : ∀ j : Fin d, u1 j = CRing.zero := by
            intro j
            have hcomb : ∀ b : Fin k, CRing.add (CRing.mul (u1 j) (v1 b)) (CRing.mul (CRing.neg (u2 j)) (v2 b)) = CRing.zero := by
              intro b
              rw [CRing.mul_comm (u1 j) (v1 b), ← hu1 b j, hu2 b j,
                  CRing.neg_mul, CRing.mul_comm (u2 j) (v2 b), CRing.add_right_neg]
            exact (hv_li (u1 j) (CRing.neg (u2 j)) hcomb).1
          have hW0 : rowVecMul (diffVec K x y) W = fun _ => CRing.zero := by
            funext col
            let b : Fin k := ⟨col.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq col.isLt (Nat.mul_comm k d))⟩
            let j : Fin d := ⟨col.val % d, Nat.mod_lt _ hd⟩
            have hcol : col = ⟨b.val * d + j.val, kronId_block_idx_lt b j⟩ :=
              Fin.ext (by change col.val = col.val / d * d + col.val % d; rw [Nat.mul_comm (col.val / d) d]; exact (Nat.div_add_mod col.val d).symm)
            rw [hcol, hu1 b j, hu1_0 j, CRing.mul_zero]
          have hD0 : diffVec K x y = fun _ => CRing.zero := by
            have := congrArg (fun v => rowVecMul v Winv) hW0
            rw [rowVecMul_zero_left, rowVecMul_assoc, hW_Winv, rowVecMul_id] at this
            exact this
          exact (diffVec_eq_zero_iff x y).mp hD0
        -- Finally: `A` CANNOT have a monolith!
        rintro ⟨μ, hμ_cong, hμ_nt, hμ_min⟩
        apply hμ_nt; intro x y; constructor
        · intro hxy
          exact hinter x y (hμ_min _ (hcong v1) hnt1 x y hxy) (hμ_min _ (hcong v2) hnt2 x y hxy)
        · intro h; subst h; exact hμ_cong.refl x

/-- **Resolution of Remark 4.10 (`rem:quasisimple-simplealg`) of arXiv:2612.02285**:
    No quasi-simple automaton can have simple synchronized algebra `R_K(A) ≃ M_d(K)`
    over any field `K` of characteristic 0 (in particular over `ℂ`). -/
theorem no_quasisimple_with_simple_algebra {d k : Nat} (A : DFA (k * d + 1))
    (H : HasSimpleSyncAlgebra K d k A) :
    ¬ A.IsQuasiSimple := by
  intro ⟨hns, σ, hσ_cong, hσ_nt, hσ_min, _⟩
  exact no_monolith_of_non_simple_simple_algebra A H hns ⟨σ, hσ_cong, hσ_nt, hσ_min⟩

end SyncAlgebraAndMain

/-! ## Section 7: Sharpness Witness (`sharpDFA5`, 5 states, `R_K ≃ M_2(K)`, non-simple, synchronizing, no monolith) -/

section SharpnessWitness

open DFA

/-- Concrete 5-state 2-letter synchronizing non-simple DFA (`a = false`, `b = true`):
    `a = (0, 2, 1, 4, 3)`, `b = (0, 0, 2, 0, 4)`.
    Wedge sum of two 3-state automata glued at state `0`, with `R_K(sharpDFA5) ≃ M_2(K)`
    for every char-0 field `K`, proving `no_monolith_of_non_simple_simple_algebra` is non-vacuous and sharp. -/
def sharpDFA5 : DFA 5 where
  Sigma := Bool
  step
    | false, ⟨0, _⟩ => ⟨0, by omega⟩
    | false, ⟨1, _⟩ => ⟨2, by omega⟩
    | false, ⟨2, _⟩ => ⟨1, by omega⟩
    | false, ⟨3, _⟩ => ⟨4, by omega⟩
    | false, ⟨4, _⟩ => ⟨3, by omega⟩
    | true,  ⟨0, _⟩ => ⟨0, by omega⟩
    | true,  ⟨1, _⟩ => ⟨0, by omega⟩
    | true,  ⟨2, _⟩ => ⟨2, by omega⟩
    | true,  ⟨3, _⟩ => ⟨0, by omega⟩
    | true,  ⟨4, _⟩ => ⟨4, by omega⟩

/-- `sharpDFA5` is synchronizing, with reset word `[true, false, true]` (`b a b`). -/
theorem sharpDFA5_sync : sharpDFA5.IsSynchronizing := by
  have hall0 : ∀ q : Fin 5, sharpDFA5.act [true, false, true] q = ⟨0, by omega⟩ := by
    intro ⟨q, hq⟩
    match q, hq with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  exact ⟨sharpDFA5.act [true, false, true], ⟨[true, false, true], fun _ => rfl⟩,
         fun p q => (hall0 p).trans (hall0 q).symm⟩

/-- `sharpDFA5` is NOT simple: `{0}, {1, 3}, {2, 4}` is a nontrivial proper congruence. -/
theorem sharpDFA5_not_simple : ¬ sharpDFA5.IsSimpleDFA := by
  let cls : Fin 5 → Nat
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 2
  let stepCls : Bool → Nat → Nat
    | false, 0 => 0
    | false, 1 => 2
    | false, 2 => 1
    | true,  0 => 0
    | true,  1 => 0
    | true,  2 => 2
    | _,     k => k
  have hcompat : ∀ (a : sharpDFA5.Sigma) (q : Fin 5), cls (sharpDFA5.step a q) = stepCls a (cls q) := by
    intro a ⟨q, hq⟩
    cases a <;> match q, hq with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  let θ : Fin 5 → Fin 5 → Prop := fun p q => cls p = cls q
  have hθ : sharpDFA5.IsCongruence θ :=
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2,
     fun a _ _ h => by dsimp only [θ]; rw [hcompat, hcompat, h]⟩
  intro hsimp
  cases hsimp θ hθ with
  | inl htriv =>
    have h13 : θ ⟨1, by omega⟩ ⟨3, by omega⟩ := rfl
    have heq := (htriv ⟨1, by omega⟩ ⟨3, by omega⟩).mp h13
    have hv : (1 : Nat) = 3 := congrArg Fin.val heq
    omega
  | inr huniv =>
    have h01 : (0 : Nat) = 1 := huniv ⟨0, by omega⟩ ⟨1, by omega⟩
    omega

/-- `sharpDFA5` has simple synchronized algebra `R_K(sharpDFA5) ≃ M_2(K)` (with `k = 2`) over any char-0 field `K`. -/
def sharpDFA5_simple_algebra (K : Type) [Field0 K] : HasSimpleSyncAlgebra K 2 2 sharpDFA5 := by
  let topLeft (M : Mat K 4) : Mat K 2 := fun i j => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hstep_kron : ∀ a : sharpDFA5.Sigma,
      augMat K (sharpDFA5.step a) = Mat.kronId (topLeft (augMat K (sharpDFA5.step a))) 2 := by
    intro a
    apply Mat.ext; intro ⟨i, hi⟩ ⟨j, hj⟩
    rw [kronId_entry (by omega : 0 < 2)]
    cases a <;> match i, hi, j, hj with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
      | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
        simp [augMat, diffVec, sharpDFA5, topLeft, CRing.sub, CRing.neg_zero, CRing.add_zero]
  have htl_kron : ∀ A : Mat K 2, topLeft (Mat.kronId A 2) = A := by
    intro A; apply Mat.ext; intro i j
    have h := kronId_block_eval (k := 2) (by omega : 0 < 2) A ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩ i j
    simp only [ite_true, Nat.zero_mul, Nat.zero_add] at h
    exact h
  have hact_kron : ∀ w : List sharpDFA5.Sigma,
      augMat K (sharpDFA5.act w) = Mat.kronId (topLeft (augMat K (sharpDFA5.act w))) 2 := by
    intro w; induction w with
    | nil =>
      have h1 : augMat K (sharpDFA5.act []) = Mat.id 4 := augMat_id
      have htl : topLeft (Mat.id (R := K) 4) = Mat.id 2 := by
        apply Mat.ext; intro ⟨i, hi⟩ ⟨j, hj⟩
        match i, hi, j, hj with
        | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ => simp [topLeft, Mat.id]
      rw [h1, htl, kronId_id (by omega : 0 < 2)]
    | cons a ws ih =>
      have h1 : augMat K (sharpDFA5.act (a :: ws)) =
          Mat.kronId (Mat.mul (topLeft (augMat K (sharpDFA5.step a))) (topLeft (augMat K (sharpDFA5.act ws)))) 2 := by
        change augMat K (comp (sharpDFA5.step a) (sharpDFA5.act ws)) = _
        rw [augMat_comp, hstep_kron a, ih, kronId_mul (by omega : 0 < 2), htl_kron, htl_kron]
      rw [h1, htl_kron]
  refine
    { hd := by omega
      hk := by omega
      U := Mat.id 4
      V := Mat.id 4
      hUV := Mat.id_mul _
      hVU := Mat.id_mul _
      X := fun f => topLeft (augMat K f)
      hconj := ?_
      hspan := ?_ }
  · intro f ⟨w, hw⟩
    have hfeq : f = sharpDFA5.act w := funext fun q => (hw q).symm
    rw [hfeq, Mat.id_mul, Mat.mul_id]
    exact hact_kron w
  · intro M
    let fid := sharpDFA5.act []
    let fa  := sharpDFA5.act [false]
    let fb  := sharpDFA5.act [true]
    let fba := sharpDFA5.act [true, false]
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let L : List (K × (Fin 5 → Fin 5)) :=
      [ (M i0 i0, fid),
        (CRing.sub (M i1 i1) (M i0 i0), fb),
        (M i0 i1, fa),
        (CRing.sub (M i1 i0) (M i0 i1), fba) ]
    refine ⟨L, ?_, ?_⟩
    · intro p hp
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨[], fun _ => rfl⟩
      · exact ⟨[true], fun _ => rfl⟩
      · exact ⟨[false], fun _ => rfl⟩
      · exact ⟨[true, false], fun _ => rfl⟩
    · have hadd_sub : ∀ a b : K, CRing.add a (CRing.sub b a) = b := by
        intro a b; simp only [CRing.sub]
        rw [CRing.add_comm b (CRing.neg a), ← CRing.add_assoc, CRing.add_right_neg, CRing.zero_add]
      have hsub_00 : topLeft (augMat K fid) i0 i0 = CRing.one ∧ topLeft (augMat K fb) i0 i0 = CRing.zero ∧
                     topLeft (augMat K fa) i0 i0 = CRing.zero ∧ topLeft (augMat K fba) i0 i0 = CRing.zero := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [fid, fa, fb, fba, sharpDFA5, DFA.act, topLeft, augMat, diffVec, i0, CRing.sub, CRing.neg_zero, CRing.add_zero]
      have hsub_01 : topLeft (augMat K fid) i0 i1 = CRing.zero ∧ topLeft (augMat K fb) i0 i1 = CRing.zero ∧
                     topLeft (augMat K fa) i0 i1 = CRing.one ∧ topLeft (augMat K fba) i0 i1 = CRing.zero := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [fid, fa, fb, fba, sharpDFA5, DFA.act, topLeft, augMat, diffVec, i0, i1, CRing.sub, CRing.neg_zero, CRing.add_zero]
      have hsub_10 : topLeft (augMat K fid) i1 i0 = CRing.zero ∧ topLeft (augMat K fb) i1 i0 = CRing.zero ∧
                     topLeft (augMat K fa) i1 i0 = CRing.one ∧ topLeft (augMat K fba) i1 i0 = CRing.one := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [fid, fa, fb, fba, sharpDFA5, DFA.act, topLeft, augMat, diffVec, i0, i1, CRing.sub, CRing.neg_zero, CRing.add_zero]
      have hsub_11 : topLeft (augMat K fid) i1 i1 = CRing.one ∧ topLeft (augMat K fb) i1 i1 = CRing.one ∧
                     topLeft (augMat K fa) i1 i1 = CRing.zero ∧ topLeft (augMat K fba) i1 i1 = CRing.zero := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [fid, fa, fb, fba, sharpDFA5, DFA.act, topLeft, augMat, diffVec, i0, i1, CRing.sub, CRing.neg_zero, CRing.add_zero]
      apply Mat.ext; intro ⟨r, hr⟩ ⟨c, hc⟩
      have hfold_entry : ∀ a b : Fin 2,
          (L.foldl (fun acc p => Mat.add acc (Mat.scale p.1 (topLeft (augMat K p.2)))) (Mat.zero 2)) a b =
          CRing.add (CRing.add (CRing.add (CRing.mul (M i0 i0) (topLeft (augMat K fid) a b))
                                          (CRing.mul (CRing.sub (M i1 i1) (M i0 i0)) (topLeft (augMat K fb) a b)))
                               (CRing.mul (M i0 i1) (topLeft (augMat K fa) a b)))
                    (CRing.mul (CRing.sub (M i1 i0) (M i0 i1)) (topLeft (augMat K fba) a b)) := by
        intro a b; simp only [L, List.foldl_cons, List.foldl_nil, Mat.add, Mat.scale, Mat.zero, CRing.zero_add]
      match r, hr, c, hc with
      | 0, _, 0, _ =>
        change _ = M i0 i0
        rw [hfold_entry i0 i0, hsub_00.1, hsub_00.2.1, hsub_00.2.2.1, hsub_00.2.2.2]
        simp only [CRing.mul_one, CRing.mul_zero, CRing.add_zero]
      | 0, _, 1, _ =>
        change _ = M i0 i1
        rw [hfold_entry i0 i1, hsub_01.1, hsub_01.2.1, hsub_01.2.2.1, hsub_01.2.2.2]
        simp only [CRing.mul_one, CRing.mul_zero, CRing.add_zero, CRing.zero_add]
      | 1, _, 0, _ =>
        change _ = M i1 i0
        rw [hfold_entry i1 i0, hsub_10.1, hsub_10.2.1, hsub_10.2.2.1, hsub_10.2.2.2]
        simp only [CRing.mul_one, CRing.mul_zero, CRing.add_zero, CRing.zero_add]
        exact hadd_sub (M i0 i1) (M i1 i0)
      | 1, _, 1, _ =>
        change _ = M i1 i1
        rw [hfold_entry i1 i1, hsub_11.1, hsub_11.2.1, hsub_11.2.2.1, hsub_11.2.2.2]
        simp only [CRing.mul_one, CRing.mul_zero, CRing.add_zero]
        exact hadd_sub (M i0 i0) (M i1 i1)

/-- Combining our main theorem with the sharpness witness: `sharpDFA5` has no monolith and is not quasi-simple. -/
theorem sharpDFA5_no_monolith (K : Type) [Field0 K] : ¬ sharpDFA5.HasMonolith :=
  no_monolith_of_non_simple_simple_algebra (K := K) (d := 2) (k := 2) sharpDFA5 (sharpDFA5_simple_algebra K) sharpDFA5_not_simple

end SharpnessWitness

end CernyNoQuasiSimpleSimpleAlg

#print axioms CernyNoQuasiSimpleSimpleAlg.no_monolith_of_non_simple_simple_algebra
#print axioms CernyNoQuasiSimpleSimpleAlg.no_quasisimple_with_simple_algebra
#print axioms CernyNoQuasiSimpleSimpleAlg.sharpDFA5_sync
#print axioms CernyNoQuasiSimpleSimpleAlg.sharpDFA5_not_simple
#print axioms CernyNoQuasiSimpleSimpleAlg.sharpDFA5_simple_algebra
#print axioms CernyNoQuasiSimpleSimpleAlg.sharpDFA5_no_monolith
