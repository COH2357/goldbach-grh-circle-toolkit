import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

open scoped BigOperators Polynomial

namespace ChebyshevCertificates.Packing

def pack (base : ℤ) (n : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, a i * base ^ i

def digit (base : ℤ) (j : ℕ) (x : ℤ) : ℤ := x / base ^ j % base

lemma pack_succ (base : ℤ) (n : ℕ) (a : ℕ → ℤ) :
    pack base (n + 1) a = a 0 + base * pack base n (fun i => a (i + 1)) := by
  unfold pack
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [pow_zero, mul_one, add_right_inj]
  exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ]; ring)

lemma pack_add (base : ℤ) (n : ℕ) (a b : ℕ → ℤ) :
    pack base n (fun i => a i + b i) = pack base n a + pack base n b := by
  simp only [pack, add_mul, Finset.sum_add_distrib]

lemma pack_sub (base : ℤ) (n : ℕ) (a b : ℕ → ℤ) :
    pack base n (fun i => a i - b i) = pack base n a - pack base n b := by
  simp only [pack, sub_mul, Finset.sum_sub_distrib]

lemma pack_scale (base s : ℤ) (n : ℕ) (a : ℕ → ℤ) :
    pack base n (fun i => s * a i) = s * pack base n a := by
  simp only [pack, mul_assoc, Finset.mul_sum]

lemma pack_nonneg {base : ℤ} (hbase : 0 ≤ base) {n : ℕ} {a : ℕ → ℤ}
    (ha : ∀ i < n, 0 ≤ a i) : 0 ≤ pack base n a :=
  Finset.sum_nonneg (fun i hi => mul_nonneg (ha i (Finset.mem_range.1 hi)) (pow_nonneg hbase _))

lemma pack_append (base : ℤ) (n m : ℕ) (a : ℕ → ℤ) :
    pack base (n + m) a =
      pack base n a + base ^ n * pack base m (fun i => a (n+i)) := by
  unfold pack
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_add]
  ring

lemma pack_lt_base_pow {base : ℤ} (hbase : 0 < base) {n : ℕ} (a : ℕ → ℤ)
    (ha : ∀ i < n, a i < base) : pack base n a < base ^ n := by
  induction n generalizing a with
  | zero => simp [pack]
  | succ n ih =>
    have htail := ih (fun i => a (i+1)) (fun i hi => ha _ (by omega))
    have htail' : pack base n (fun i => a (i+1)) ≤ base^n - 1 := by omega
    have hmul := mul_le_mul_of_nonneg_left htail' hbase.le
    rw [pack_succ, pow_succ']
    linarith only [hmul, ha 0 (by omega)]

theorem pack_ediv_split {base : ℤ} (hbase : 0 < base) (m n : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i < m, 0 ≤ a i ∧ a i < base) :
    pack base (m+n) a / base^m = pack base n (fun i => a (m+i)) := by
  have hpos : 0 < base^m := pow_pos hbase _
  have hp0 := pack_nonneg hbase.le (fun i hi => (ha i hi).1)
  have hp1 := pack_lt_base_pow hbase a (fun i hi => (ha i hi).2)
  rw [pack_append, Int.add_mul_ediv_left _ _ hpos.ne',
    Int.ediv_eq_zero_of_lt hp0 hp1, zero_add]

theorem pack_emod_split {base : ℤ} (hbase : 0 < base) (m n : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i < m, 0 ≤ a i ∧ a i < base) :
    pack base (m+n) a % base^m = pack base m a := by
  have hp0 := pack_nonneg hbase.le (fun i hi => (ha i hi).1)
  have hp1 := pack_lt_base_pow hbase a (fun i hi => (ha i hi).2)
  rw [pack_append, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hp0 hp1]

/-- Extract a run of digits with one division and one remainder. This turns
fixed linear stencils of grid values into a bounded number of packed operations. -/
theorem pack_window {base : ℤ} (hbase : 0 < base) (start len rest : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i < start+len, 0 ≤ a i ∧ a i < base) :
    (pack base (start+(len+rest)) a / base^start) % base^len =
      pack base len (fun i => a (start+i)) := by
  rw [pack_ediv_split hbase start (len+rest) a (fun i hi => ha i (by omega)),
    pack_emod_split hbase len rest (fun i => a (start+i)) (fun i hi => ha _ (by omega))]

theorem digit_pack {base : ℤ} (hbase : 0 < base) {n j : ℕ} (hj : j < n)
    (a : ℕ → ℤ) (ha : ∀ i < n, 0 ≤ a i ∧ a i < base) :
    digit base j (pack base n a) = a j := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    have h₀ := ha 0 (by omega)
    rw [pack_succ]
    cases j with
    | zero =>
      rw [digit, pow_zero, Int.ediv_one, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt h₀.1 h₀.2]
    | succ j =>
      rw [digit, pow_succ',
        ← Int.ediv_ediv_of_nonneg hbase.le, Int.add_mul_ediv_left _ _ hbase.ne',
        Int.ediv_eq_zero_of_lt h₀.1 h₀.2, zero_add]
      exact ih (by omega) (fun i => a (i + 1)) (fun i hi => ha _ (by omega))

theorem guarded_eval_digit {base guard : ℤ} (hbase : 0 < base) {p : ℤ[X]} {n j : ℕ}
    (hdeg : p.natDegree < n) (hj : j < n)
    (hbound : ∀ i < n, -guard ≤ p.coeff i ∧ p.coeff i < base - guard) :
    digit base j (p.eval base + pack base n (fun _ => guard)) = p.coeff j + guard := by
  rw [Polynomial.eval_eq_sum_range' hdeg base]
  change digit base j (pack base n p.coeff + pack base n (fun _ => guard)) = _
  rw [← pack_add]
  exact digit_pack hbase hj _ (fun i hi => ⟨by linarith [(hbound i hi).1],
    by linarith [(hbound i hi).2]⟩)

/-- A guarded multiplication reads the true signed convolution coefficient from
one digit, with no conditions on the signs of the packed input coefficients. -/
theorem guarded_mul_digit {base guard : ℤ} (hbase : 0 < base) {p q : ℤ[X]} {n j : ℕ}
    (hdeg : (p*q).natDegree < n) (hj : j < n)
    (hbound : ∀ i < n, -guard ≤ (p*q).coeff i ∧ (p*q).coeff i < base - guard) :
    digit base j (p.eval base * q.eval base + pack base n (fun _ => guard)) =
      (p*q).coeff j + guard := by
  rw [← Polynomial.eval_mul]
  exact guarded_eval_digit hbase hdeg hj hbound

theorem guarded_convolution_digit {base guard : ℤ} (hbase : 0 < base) {p q : ℤ[X]}
    {n j : ℕ} (hdeg : (p*q).natDegree < n) (hj : j < n)
    (hbound : ∀ i < n, -guard ≤ (p*q).coeff i ∧ (p*q).coeff i < base - guard) :
    digit base j (p.eval base * q.eval base + pack base n (fun _ => guard)) - guard =
      ∑ ab ∈ Finset.antidiagonal j, p.coeff ab.1 * q.coeff ab.2 := by
  rw [guarded_mul_digit hbase hdeg hj hbound, add_sub_cancel_right, Polynomial.coeff_mul]

theorem guarded_conv_re {base guard : ℤ} (hbase : 0 < base) {a b c d : ℤ[X]}
    {n j : ℕ} (hdeg : (a*c-b*d).natDegree < n) (hj : j < n)
    (hbound : ∀ i < n, -guard ≤ (a*c-b*d).coeff i ∧ (a*c-b*d).coeff i < base - guard) :
    digit base j (a.eval base*c.eval base - b.eval base*d.eval base +
        pack base n (fun _ => guard)) - guard = (a*c-b*d).coeff j := by
  rw [← Polynomial.eval_mul, ← Polynomial.eval_mul, ← Polynomial.eval_sub,
    guarded_eval_digit hbase hdeg hj hbound, add_sub_cancel_right]

theorem guarded_conv_im {base guard : ℤ} (hbase : 0 < base) {a b c d : ℤ[X]}
    {n j : ℕ} (hdeg : ((a+b)*(c+d)-a*c-b*d).natDegree < n) (hj : j < n)
    (hbound : ∀ i < n, -guard ≤ ((a+b)*(c+d)-a*c-b*d).coeff i ∧
      ((a+b)*(c+d)-a*c-b*d).coeff i < base - guard) :
    digit base j ((a.eval base+b.eval base)*(c.eval base+d.eval base) -
          a.eval base*c.eval base - b.eval base*d.eval base + pack base n (fun _ => guard)) -
        guard = ((a+b)*(c+d)-a*c-b*d).coeff j := by
  have h := guarded_eval_digit hbase hdeg hj hbound
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add] at h
  rw [h, add_sub_cancel_right]

/-- With an even transform length, Bluestein wraps by adding the two linear
convolution coefficients j and j+n. The guard is subtracted twice. -/
theorem guarded_wrap {base guard : ℤ} (hbase : 0 < base) {p : ℤ[X]} {n j : ℕ}
    (hdeg : p.natDegree < 2*n) (hj : j < n)
    (hbound : ∀ i < 2*n, -guard ≤ p.coeff i ∧ p.coeff i < base - guard) :
    let y := p.eval base + pack base (2*n) (fun _ => guard)
    digit base j y + digit base (j+n) y - 2*guard = p.coeff j + p.coeff (j+n) := by
  dsimp
  rw [guarded_eval_digit hbase hdeg (by omega : j < 2*n) hbound,
    guarded_eval_digit hbase hdeg (by omega : j+n < 2*n) hbound]
  ring

private theorem testBit_digit {w j x : ℕ} {c : ℤ}
    (hd : digit ((2 : ℤ)^(w+1)) j (x : ℤ) = c) :
    x.testBit (j*(w+1)+w) = decide ((2 : ℤ)^w ≤ c) := by
  let v := x / (2^(w+1))^j % 2^(w+1)
  have hv : (v : ℤ) = c := by
    calc
      (v : ℤ) = digit ((2 : ℤ)^(w+1)) j (x : ℤ) := by
        unfold v digit
        push_cast
        rfl
      _ = c := hd
  have hvn : v < 2^(w+1) := Nat.mod_lt _ (by positivity)
  have hsplit : x.testBit (j*(w+1)+w) = v.testBit w := by
    dsimp [v]
    rw [Nat.testBit_mod_two_pow]
    simp only [Nat.lt_succ_self, decide_true, Bool.true_and]
    rw [← pow_mul, Nat.testBit_div_two_pow]
    congr 1
    ring
  rw [hsplit, Nat.testBit_eq_decide_div_mod_eq, ← hv]
  congr 1
  have hdiv : v / 2^w < 2 := by
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa [pow_succ, mul_comm] using hvn)
  by_cases h : (2 : ℕ)^w ≤ v
  · have hcast : (2 : ℤ)^w ≤ (v : ℤ) := by exact_mod_cast h
    have hdivge : 1 ≤ v / 2^w := by
      exact (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using h)
    have heq : v / 2^w = 1 := by omega
    simp [heq, hcast]
  · have hcast : ¬ (2 : ℤ)^w ≤ (v : ℤ) := by exact_mod_cast h
    simp [Nat.div_eq_of_lt (not_le.mp h), hcast]

theorem testBit_pack {w n j : ℕ} (hj : j < n) (f : ℕ → ℤ)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < (2 : ℤ)^(w+1)) :
    (pack ((2 : ℤ)^(w+1)) n f).toNat.testBit (j*(w+1)+w) =
      decide ((2 : ℤ)^w ≤ f j) := by
  have hp : 0 ≤ pack ((2 : ℤ)^(w+1)) n f :=
    pack_nonneg (by positivity) (fun i hi => (hf i hi).1)
  apply testBit_digit
  rw [Int.toNat_of_nonneg hp]
  exact digit_pack (by positivity) hj f hf

/-- A single packed guard comparison certifies every individual inequality. -/
theorem le_of_guard_mask {w n : ℕ} (a b : ℕ → ℤ)
    (ha : ∀ i < n, 0 ≤ a i ∧ a i < (2 : ℤ)^w)
    (hb : ∀ i < n, 0 ≤ b i ∧ b i < (2 : ℤ)^w)
    (h : let B := (2 : ℤ)^(w+1); let G := pack B n (fun _ => (2 : ℤ)^w)
      (((G + pack B n b - pack B n a).toNat) &&& G.toNat) = G.toNat) :
    ∀ i < n, a i ≤ b i := by
  intro i hi
  let B := (2 : ℤ)^(w+1)
  let G := pack B n (fun _ => (2 : ℤ)^w)
  have hm := congrArg (fun (x : ℕ) => x.testBit (i*(w+1)+w)) h
  have hgb : G.toNat.testBit (i*(w+1)+w) = true := by
    rw [testBit_pack hi _]
    · simp
    · intro k hk
      have hpw : 0 < (2 : ℤ)^w := by positivity
      exact ⟨hpw.le, by rw [pow_succ]; omega⟩
  have hp : G + pack B n b - pack B n a =
      pack B n (fun i => (2 : ℤ)^w + b i - a i) := by rw [pack_sub, pack_add]
  have hbds : ∀ j < n, 0 ≤ (2 : ℤ)^w + b j - a j ∧
      (2 : ℤ)^w + b j - a j < (2 : ℤ)^(w+1) := by
    intro j hj
    rw [pow_succ]
    obtain ⟨hal,hau⟩ := ha j hj
    obtain ⟨hbl,hbu⟩ := hb j hj
    omega
  change ((G + pack B n b - pack B n a).toNat &&& G.toNat).testBit _ =
    G.toNat.testBit _ at hm
  rw [Nat.testBit_land, hgb, Bool.and_true, hp, testBit_pack hi _ hbds] at hm
  have he := of_decide_eq_true hm
  omega

/-- A signed stencil needs only a guard on its difference from the cap. -/
theorem le_cap_of_guard_mask {w n : ℕ} (a : ℕ → ℤ) (cap : ℤ)
    (ha : ∀ i < n,
      0 ≤ (2 : ℤ)^w + cap - a i ∧ (2 : ℤ)^w + cap - a i < (2 : ℤ)^(w+1))
    (h : let B := (2 : ℤ)^(w+1); let G := pack B n (fun _ => (2 : ℤ)^w)
      (((G + pack B n (fun _ => cap) - pack B n a).toNat) &&& G.toNat) = G.toNat) :
    ∀ i < n, a i ≤ cap := by
  intro i hi
  let B := (2 : ℤ)^(w+1)
  let G := pack B n (fun _ => (2 : ℤ)^w)
  have hm := congrArg (fun (x : ℕ) => x.testBit (i*(w+1)+w)) h
  have hgb : G.toNat.testBit (i*(w+1)+w) = true := by
    rw [testBit_pack hi _]
    · simp
    · intro k hk
      have hpw : 0 < (2 : ℤ)^w := by positivity
      exact ⟨hpw.le, by rw [pow_succ]; omega⟩
  have hp : G + pack B n (fun _ => cap) - pack B n a =
      pack B n (fun j => (2 : ℤ)^w + cap - a j) := by rw [pack_sub, pack_add]
  change ((G + pack B n (fun _ => cap) - pack B n a).toNat &&& G.toNat).testBit _ =
    G.toNat.testBit _ at hm
  rw [Nat.testBit_land, hgb, Bool.and_true, hp, testBit_pack hi _ ha] at hm
  have he := of_decide_eq_true hm
  omega

def runDigits (base : ℤ) (len start : ℕ) (x : ℤ) : ℤ :=
  (x / base^start) % base^len

def bernsteinLeft18 (base : ℤ) (len : ℕ) (x : ℤ) : ℤ :=
  -2 * runDigits base len 0 x + 15 * runDigits base len 1 x +
    6 * runDigits base len 2 x - runDigits base len 3 x

def bernsteinRight18 (base : ℤ) (len : ℕ) (x : ℤ) : ℤ :=
  -runDigits base len 0 x + 6 * runDigits base len 1 x +
    15 * runDigits base len 2 x - 2 * runDigits base len 3 x

private theorem runDigits_eq {base : ℤ} (hbase : 0 < base) (n : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i<n+3, 0 ≤ a i ∧ a i < base) {s : ℕ} (hs : s ≤ 3) :
    runDigits base n s (pack base (n+3) a) = pack base n (fun i => a (i+s)) := by
  unfold runDigits
  rw [show n+3=s+(n+(3-s)) by omega,
    pack_window hbase s n (3-s) a (fun i hi => ha _ (by omega))]
  simp [Nat.add_comm]

theorem bernsteinLeft18_pack {base : ℤ} (hbase : 0 < base) (n : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i<n+3, 0 ≤ a i ∧ a i < base) :
    bernsteinLeft18 base n (pack base (n+3) a) =
      pack base n (fun j => -2*a j+15*a (j+1)+6*a (j+2)-a (j+3)) := by
  unfold bernsteinLeft18
  rw [runDigits_eq hbase n a ha (by decide : (0:ℕ)≤3),
    runDigits_eq hbase n a ha (by decide : (1:ℕ)≤3),
    runDigits_eq hbase n a ha (by decide : (2:ℕ)≤3),
    runDigits_eq hbase n a ha (by decide : (3:ℕ)≤3)]
  simp only [pack_sub, pack_add, pack_scale, Nat.add_zero]

theorem bernsteinRight18_pack {base : ℤ} (hbase : 0 < base) (n : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i<n+3, 0 ≤ a i ∧ a i < base) :
    bernsteinRight18 base n (pack base (n+3) a) =
      pack base n (fun j => -a j+6*a (j+1)+15*a (j+2)-2*a (j+3)) := by
  unfold bernsteinRight18
  rw [runDigits_eq hbase n a ha (by decide : (0:ℕ)≤3),
    runDigits_eq hbase n a ha (by decide : (1:ℕ)≤3),
    runDigits_eq hbase n a ha (by decide : (2:ℕ)≤3),
    runDigits_eq hbase n a ha (by decide : (3:ℕ)≤3)]
  have hneg : pack base n (fun j => -a j) = -pack base n a := by
    simpa only [neg_one_mul] using pack_scale base (-1) n a
  simp only [pack_sub, pack_add, pack_scale, Nat.add_zero, hneg]

section Hadamard

def natPack (base n : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, a i * base ^ i

theorem natPack_cast (base n : ℕ) (a : ℕ → ℕ) :
    (natPack base n a : ℤ) = pack (base : ℤ) n (fun i => (a i : ℤ)) := by
  simp [natPack, pack]

private theorem natPack_lt_base_pow {base n : ℕ} (hbase : 0 < base) (a : ℕ → ℕ)
    (ha : ∀ i < n, a i < base) :
    natPack base n a < base^n := by
  have h := pack_lt_base_pow (by exact_mod_cast hbase : 0 < (base : ℤ))
    (fun i => (a i : ℤ)) (fun i hi => by exact_mod_cast ha i hi)
  rw [← natPack_cast] at h
  exact_mod_cast h

theorem bit_natPack_of_slot {w n i j : ℕ} (hi : i < n) (hj : j < w) (a : ℕ → ℕ)
    (ha : ∀ k < n, a k < 2^w) :
    (natPack (2^w) n a).testBit (i*w+j) = (a i).testBit j := by
  let x := natPack (2^w) n a
  have hd : ((x / (2^w)^i % (2^w) : ℕ) : ℤ) = (a i : ℤ) := by
    push_cast
    change digit ((2 : ℤ)^w) i (x : ℤ) = (a i : ℤ)
    unfold x
    rw [natPack_cast]
    push_cast
    exact digit_pack (by positivity) hi (fun k => (a k : ℤ))
      (fun k hk => ⟨by positivity, by exact_mod_cast ha k hk⟩)
  have hdn : x / (2^w)^i % 2^w = a i := by exact_mod_cast hd
  change x.testBit (i*w+j) = _
  rw [← hdn, Nat.testBit_mod_two_pow]
  simp only [hj, decide_true, Bool.true_and]
  rw [← pow_mul, Nat.testBit_div_two_pow]
  congr 1
  ring

private theorem bit_natPack_outside {w n k : ℕ} (h : w*n ≤ k) (a : ℕ → ℕ)
    (ha : ∀ i < n, a i < 2^w) : (natPack (2^w) n a).testBit k = false := by
  have hx := natPack_lt_base_pow (by positivity : (0 : ℕ) < 2^w) a ha
  rw [← pow_mul] at hx
  have hx2 : natPack (2^w) n a < 2^k := by
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hx2]
  simp

private theorem bit_index_split (w k : ℕ) :
    k/w*w + k%w = k := by
  simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div k w

theorem natPack_select {w n : ℕ} (hw : 0 < w) (a : ℕ → ℕ) (f : ℕ → Bool)
    (ha : ∀ i < n, a i < 2^w) :
    natPack (2^w) n a &&& natPack (2^w) n (fun i => if f i then 2^w-1 else 0) =
      natPack (2^w) n (fun i => if f i then a i else 0) := by
  let mask := fun i => if f i then 2^w-1 else 0
  let selected := fun i => if f i then a i else 0
  have hm : ∀ i < n, mask i < 2^w := by
    intro i hi
    have hp : 0 < (2 : ℕ)^w := by positivity
    cases h : f i <;> simp [mask, h]
  have hs : ∀ i < n, selected i < 2^w := by
    intro i hi
    cases h : f i <;> simp [selected, h, ha i hi]
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k / w
  let j := k % w
  have hidx : i*w+j=k := bit_index_split w k
  have hj : j<w := Nat.mod_lt k hw
  change (natPack (2^w) n a &&& natPack (2^w) n mask).testBit k =
    (natPack (2^w) n selected).testBit k
  rw [Nat.testBit_land]
  by_cases h : i<n
  · rw [← hidx, bit_natPack_of_slot h hj a ha, bit_natPack_of_slot h hj mask hm,
      bit_natPack_of_slot h hj selected hs]
    cases hf : f i <;> simp [mask, selected, hf, Nat.testBit_two_pow_sub_one, hj]
  · have ho : w*n ≤ k := by
      have hh := Nat.mul_le_mul_right w (Nat.le_of_not_gt h)
      calc
        w*n = n*w := Nat.mul_comm _ _
        _ ≤ i*w := hh
        _ ≤ i*w+j := Nat.le_add_right _ _
        _ = k := hidx
    rw [bit_natPack_outside ho a ha, bit_natPack_outside ho selected hs]
    simp

private theorem bitSpread_input {w n l : ℕ} (hw : 0 < w) (hl : l < w)
    (b : ℕ → ℕ) (hb : ∀ i < n, b i < 2^w) :
    ((natPack (2^w) n b >>> l) &&& natPack (2^w) n (fun _ => 1)) =
      natPack (2^w) n (fun i => if (b i).testBit l then 1 else 0) := by
  let ones := fun _ : ℕ => 1
  let pick := fun i => if (b i).testBit l then 1 else 0
  have hOne : 1 < (2 : ℕ)^w := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
  have hm : ∀ i < n, ones i < 2^w := fun _ _ => hOne
  have hs : ∀ i < n, pick i < 2^w := by
    intro i hi
    cases h : (b i).testBit l <;> simp [pick, h, hOne]
  change ((natPack (2^w) n b >>> l) &&& natPack (2^w) n ones) = natPack (2^w) n pick
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k/w
  let j := k%w
  have hidx : i*w+j=k := bit_index_split w k
  have hj : j<w := Nat.mod_lt k hw
  rw [Nat.testBit_land, ← hidx]
  by_cases h : i<n
  · rw [bit_natPack_of_slot h hj ones hm, bit_natPack_of_slot h hj pick hs]
    by_cases hj₀ : j=0
    · rw [hj₀]
      rw [Nat.testBit_shiftRight]
      have he : l + (i*w+0) = i*w+l := by omega
      rw [he, bit_natPack_of_slot h hl b hb]
      cases hb₀ : (b i).testBit l <;> simp [ones, pick, hb₀]
    · have hon : (1 : ℕ).testBit j = false := by
        cases hbit : (1 : ℕ).testBit j with
        | false => rfl
        | true => exact False.elim (hj₀ (Nat.testBit_one_eq_true_iff_self_eq_zero.1 hbit))
      cases hb₀ : (b i).testBit l <;> simp [ones, pick, hb₀, hon]
  · have ho : w*n ≤ i*w+j := by
      have hh := Nat.mul_le_mul_right w (Nat.le_of_not_gt h)
      calc
        w*n = n*w := Nat.mul_comm _ _
        _ ≤ i*w := hh
        _ ≤ i*w+j := Nat.le_add_right _ _
    rw [bit_natPack_outside ho ones hm, bit_natPack_outside ho pick hs]
    simp

/-- Extract one bit from each multiplier field, expand it to the full field,
and select the corresponding entries of the first packet. -/
theorem packed_bit_select {w n l : ℕ} (hw : 0 < w) (hl : l < w)
    (a b : ℕ → ℕ) (ha : ∀ i<n, a i<2^w) (hb : ∀ i<n, b i<2^w) :
    natPack (2^w) n a &&&
      (((natPack (2^w) n b >>> l) &&& natPack (2^w) n (fun _ => 1))*(2^w-1)) =
      natPack (2^w) n (fun i => if (b i).testBit l then a i else 0) := by
  rw [bitSpread_input hw hl b hb]
  have hmask : natPack (2^w) n (fun i => if (b i).testBit l then 1 else 0) * (2^w-1) =
      natPack (2^w) n (fun i => if (b i).testBit l then 2^w-1 else 0) := by
    unfold natPack
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    cases hb₀ : (b i).testBit l <;> simp [hb₀, mul_comm]
  rw [hmask]
  exact natPack_select hw a (fun i => (b i).testBit l) ha

private theorem low_bits_sum (x p : ℕ) (h : x < 2^p) :
    (∑ i ∈ Finset.range p, if x.testBit i then 2^i else 0) = x := by
  induction p generalizing x with
  | zero =>
    have hx : x=0 := Nat.lt_one_iff.1 (by simpa using h)
    simp [hx]
  | succ p ih =>
    have hp : x/2 < 2^p := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    have low : (if x.testBit 0 then (1 : ℕ) else 0) = x%2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [Finset.sum_range_succ']
    simp only [← Nat.testBit_div_two, pow_succ]
    have hsum : (∑ i ∈ Finset.range p, if (x/2).testBit i then 2^i*2 else 0) =
        (∑ i ∈ Finset.range p, if (x/2).testBit i then 2^i else 0)*2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      cases (x/2).testBit i <;> simp
    rw [show (2 : ℕ)^0 = 1 by rfl, hsum, ih (x/2) hp, low]
    omega

/-- Unpack-free pointwise multiplication. The coefficient bound is needed for
selecting bits from the input slots, and no carry restriction is needed for the
polynomial identity on the output side. -/
theorem packed_hadamard {w n p : ℕ} (hw : 0 < w) (hp : p ≤ w)
    (a b : ℕ → ℕ) (ha : ∀ i<n, a i<2^w) (hb : ∀ i<n, b i<2^p) :
    (∑ l ∈ Finset.range p, 2^l *
        (natPack (2^w) n a &&&
          (((natPack (2^w) n b >>> l) &&& natPack (2^w) n (fun _ => 1))*(2^w-1)))) =
      natPack (2^w) n (fun i => a i*b i) := by
  have hb' : ∀ i<n, b i<2^w := fun i hi =>
    (hb i hi).trans_le (Nat.pow_le_pow_right (by decide) hp)
  calc
    _ = ∑ l ∈ Finset.range p, 2^l * natPack (2^w) n
          (fun i => if (b i).testBit l then a i else 0) := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [packed_bit_select hw ((Finset.mem_range.1 hl).trans_le hp) a b ha hb']
    _ = ∑ i ∈ Finset.range n, a i * b i * (2^w)^i := by
        unfold natPack
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        have hprod : a i * b i * (2^w)^i =
            ∑ l ∈ Finset.range p, a i * (if (b i).testBit l then 2^l else 0) * (2^w)^i := by
          conv_lhs => rw [← low_bits_sum (b i) p (hb i (Finset.mem_range.1 hi))]
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hprod]
        apply Finset.sum_congr rfl
        intro l hl
        cases (b i).testBit l <;> simp [mul_comm, mul_assoc, mul_left_comm]
    _ = _ := rfl

/-- Shift every digit separately, clipping the bits that enter from the
next more significant digit in the global shift. -/
theorem packed_shift_right {w n r : ℕ} (hw : 0 < w) (hr : r ≤ w)
    (a : ℕ → ℕ) (ha : ∀ i<n, a i<2^w) :
    ((natPack (2^w) n a >>> r) &&& natPack (2^w) n (fun _ => 2^(w-r)-1)) =
      natPack (2^w) n (fun i => a i >>> r) := by
  let mask := fun _ : ℕ => 2^(w-r)-1
  let shifted := fun i => a i >>> r
  have hm : ∀ i<n, mask i < 2^w := by
    intro i hi
    have hp : (0 : ℕ) < 2^(w-r) := by positivity
    have hle : (2 : ℕ)^(w-r) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
    change 2^(w-r)-1 < (2 : ℕ)^w
    omega
  have hs : ∀ i<n, shifted i < 2^w := by
    intro i hi
    change (a i >>> r) < 2^w
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt (ha i hi)
  change ((natPack (2^w) n a >>> r) &&& natPack (2^w) n mask) = natPack (2^w) n shifted
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k/w
  let j := k%w
  have hidx : i*w+j=k := bit_index_split w k
  have hj : j<w := Nat.mod_lt k hw
  rw [Nat.testBit_land, ← hidx]
  by_cases hi : i<n
  · rw [bit_natPack_of_slot hi hj mask hm, bit_natPack_of_slot hi hj shifted hs]
    change ((natPack (2^w) n a >>> r).testBit (i*w+j) && (2^(w-r)-1).testBit j) =
      (a i >>> r).testBit j
    rw [Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    by_cases h : j+r < w
    · have hmj : j < w-r := by omega
      have he : r+(i*w+j)=i*w+(r+j) := by ring
      rw [he, bit_natPack_of_slot hi (by omega : r+j<w) a ha]
      simp [hmj]
    · have hn : ¬ j < w-r := by omega
      have hpow : a i < 2^(r+j) := (ha i hi).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hzero : (a i).testBit (r+j)=false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hpow]
        simp
      simp [hn, hzero]
  · have ho : w*n ≤ i*w+j := by
      calc
        w*n = n*w := Nat.mul_comm _ _
        _ ≤ i*w := Nat.mul_le_mul_right w (Nat.le_of_not_gt hi)
        _ ≤ _ := Nat.le_add_right _ _
    rw [bit_natPack_outside ho mask hm, bit_natPack_outside ho shifted hs]
    simp

theorem natPack_add {base n : ℕ} (a b : ℕ → ℕ) :
    natPack base n a + natPack base n b = natPack base n (fun i => a i+b i) := by
  simp only [natPack, add_mul, Finset.sum_add_distrib]

theorem packed_round_right {w n r : ℕ} (hw : 0 < w) (hr : r ≤ w)
    (a : ℕ → ℕ) (hadd : ∀ i<n, a i + 2^(r-1) < 2^w) :
    (((natPack (2^w) n a + natPack (2^w) n (fun _ => 2^(r-1))) >>> r) &&&
      natPack (2^w) n (fun _ => 2^(w-r)-1)) =
      natPack (2^w) n (fun i => (a i + 2^(r-1)) / 2^r) := by
  rw [natPack_add]
  exact (packed_shift_right hw hr _ hadd).trans (by simp [Nat.shiftRight_eq_div_pow])

end Hadamard

end ChebyshevCertificates.Packing
