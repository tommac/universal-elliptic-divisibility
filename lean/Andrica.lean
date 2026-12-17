module
public import EDSBridge
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Real.Sqrt

/-! Andrica's conjecture and integers closed under Hasse intervals.
The equivalence is unconditional. Neither side is asserted here. -/
@[expose] public section
namespace EDSBridge

variable {p q r n m z : ℕ}

/-- The largest integer no greater than (√p + 1)². -/
def upper (p : ℕ) : ℕ := p + 1 + Nat.sqrt (4*p)

/-- Positive integer in the Hasse interval at p. -/
def HasseOrder (p m : ℕ) : Prop :=
  0 < m ∧ m ≤ upper p ∧ p + 1 ≤ m + Nat.sqrt (4*p)

/-- All orders in the Hasse interval divide n at every prime divisor. -/
def HasseClosed (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → ∀ m, HasseOrder p m → m ∣ n

def LargestPrime (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ≤ p

def Consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r → q ≤ r

def IntegerAndrica : Prop := ∀ p q, Consecutive p q → q ≤ upper p

def Andrica : Prop :=
  ∀ p q, Consecutive p q → Real.sqrt q - Real.sqrt p < 1

theorem upper_monotone : Monotone upper := by
  intro r p h
  exact Nat.add_le_add (Nat.add_le_add_right h 1) (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 4 h))

theorem largestPrime_exists (hn : 1 < n) : ∃ p, LargestPrime p n := by
  have h := Nat.nonempty_primeFactors.mpr hn
  obtain ⟨hp, hd, hn0⟩ := Nat.mem_primeFactors.mp (Finset.max'_mem n.primeFactors h)
  exact ⟨_, hp, hd, fun r hr hrn =>
    Finset.le_max' n.primeFactors r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩)⟩

theorem consecutive_exists (hp : p.Prime) : ∃ q, Consecutive p q := by
  have h := Nat.exists_infinite_primes (p+1)
  exact ⟨Nat.find h, hp, (Nat.find_spec h).2, (Nat.find_spec h).1,
    fun _ hr hl => Nat.find_min' h ⟨hl, hr⟩⟩

theorem J_dvd_factorial (z : ℕ) : J z ∣ Nat.factorial z := by
  apply Finset.lcm_dvd
  intro x hx
  exact Nat.dvd_factorial (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2

theorem prime_dvd_J_iff (hp : p.Prime) : p ∣ J z ↔ p ≤ z := by
  refine ⟨fun hd => ?_, small_dvd_J hp.pos⟩
  have hf := dvd_trans hd (J_dvd_factorial z)
  clear hd
  induction z with
  | zero => exact False.elim (hp.not_dvd_one hf)
  | succ z ih =>
    rw [Nat.factorial_succ] at hf
    rcases hp.dvd_mul.mp hf with h | h
    · exact Nat.le_of_dvd (Nat.succ_pos _) h
    · exact Nat.le_succ_of_le (ih h)

theorem eight_dvd_of_even (hc : HasseClosed n) (hd : 2 ∣ n) : 8 ∣ n := by
  have h5 := hc 2 Nat.prime_two hd 5 (by
    unfold HasseOrder upper
    rw [← (show 2 = Nat.sqrt (4*2) from Nat.eq_sqrt'.mpr (by decide))]
    decide)
  exact hc 5 (by decide) h5 8 (by
    unfold HasseOrder upper
    rw [← (show 4 = Nat.sqrt (4*5) from Nat.eq_sqrt'.mpr (by decide))]
    decide)

theorem eight_dvd_of_closed (hc : HasseClosed n) (hn : 1 < n) : 8 ∣ n := by
  obtain ⟨p, hp, hd, _⟩ := largestPrime_exists hn
  apply eight_dvd_of_even hc
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact hd
  · have hh : HasseOrder p (p+1) := by unfold HasseOrder upper; omega
    exact dvd_trans (by omega : 2 ∣ p+1) (hc p hp hd _ hh)

theorem gap_of_closed (h : Consecutive p q) (hl : LargestPrime p n)
    (hc : HasseClosed n) : upper p < q := by
  by_contra! hq
  have hlt := h.2.2.1
  have hh : HasseOrder p q := ⟨by omega, hq, by omega⟩
  exact (Nat.not_le_of_gt hlt) (hl.2.2 q h.2.1 (hc p h.1 hl.2.1 q hh))

/-- Every multiple supported on primes ≤ p works as well. -/
theorem closed_multiple (h : Consecutive p q) (hg : upper p < q)
    (hn : n ≠ 0) (hd : J (upper p) ∣ n)
    (hs : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ upper p) :
    1 < n ∧ LargestPrime p n ∧ HasseClosed n := by
  have hdp : p ∣ n :=
    dvd_trans (small_dvd_J h.1.pos (by unfold upper; omega : p ≤ upper p)) hd
  have hl : LargestPrime p n := by
    refine ⟨h.1, hdp, ?_⟩
    intro r hr hrn
    by_contra! hpr
    exact (Nat.not_le_of_gt hg) ((h.2.2.2 r hr hpr).trans (hs r hr hrn))
  refine ⟨h.1.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdp), hl, ?_⟩
  intro r hr hrn m hm
  exact dvd_trans (small_dvd_J hm.1 (hm.2.1.trans (upper_monotone (hl.2.2 r hr hrn)))) hd

theorem gap_iff_J (h : Consecutive p q) :
    upper p < q ↔ 1 < J (upper p) ∧ LargestPrime p (J (upper p)) ∧ HasseClosed (J (upper p)) :=
  ⟨fun hg => closed_multiple h hg (J_ne_zero _) (dvd_refl _) fun _ hr => (prime_dvd_J_iff hr).mp,
    fun hw => gap_of_closed h hw.2.1 hw.2.2⟩

theorem gap_iff_closed (h : Consecutive p q) :
    upper p < q ↔ ∃ n, 1 < n ∧ LargestPrime p n ∧ HasseClosed n :=
  ⟨fun hg => ⟨_, (gap_iff_J h).mp hg⟩, by
    rintro ⟨_, _, hl, hc⟩
    exact gap_of_closed h hl hc⟩

theorem failure_iff_closed : ¬IntegerAndrica ↔ ∃ n, 1 < n ∧ HasseClosed n := by
  constructor
  · intro fail
    by_contra hn
    apply fail
    intro p q h
    by_contra! hg
    obtain ⟨n, hn1, _, hc⟩ := (gap_iff_closed h).mp hg
    exact hn ⟨n, hn1, hc⟩
  · rintro ⟨n, hn, hc⟩ ha
    obtain ⟨p, hl⟩ := largestPrime_exists hn
    obtain ⟨q, h⟩ := consecutive_exists hl.1
    exact (Nat.not_le_of_gt (gap_of_closed h hl hc)) (ha p q h)

theorem four_mul_prime_ne_sq (hp : p.Prime) (m : ℕ) : 4*p ≠ m^2 := by
  intro he
  change 2^2 * p = m^2 at he
  have hf := congrArg (fun x : ℕ => x.factorization p) he
  change (2^2*p).factorization p = (m^2).factorization p at hf
  rw [Nat.factorization_mul (by decide) hp.ne_zero, Finsupp.add_apply,
    Nat.factorization_pow, hp.factorization_self, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hf
  omega

theorem strict_sqrt_bounds (hp : p.Prime) :
    (Nat.sqrt (4*p) : ℝ) < 2 * Real.sqrt p ∧
    2 * Real.sqrt p < (Nat.sqrt (4*p) : ℝ) + 1 := by
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have h₁ : (Nat.sqrt (4*p) : ℝ)^2 < 4*(p : ℝ) := by
    exact_mod_cast (Nat.sqrt_le' (4*p)).lt_of_ne (four_mul_prime_ne_sq hp _).symm
  have h₂ : 4*(p : ℝ) < ((Nat.sqrt (4*p) : ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (4*p)
  constructor
  · by_contra! h
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  · by_contra! h
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (4*p))]

theorem sqrt_gap_iff (hp : p.Prime) (q : ℕ) :
    Real.sqrt q - Real.sqrt p < 1 ↔ q ≤ upper p := by
  rw [sub_lt_iff_lt_add, Real.sqrt_lt (Nat.cast_nonneg _) (by positivity)]
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  obtain ⟨h₁, h₂⟩ := strict_sqrt_bounds hp
  unfold upper
  constructor
  · intro h
    by_contra! hl
    have hcast : (p : ℝ)+1+(Nat.sqrt (4*p) : ℝ)+1 ≤ (q : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hl)
    nlinarith
  · intro h
    have hcast : (q : ℝ) ≤ (p : ℝ)+1+(Nat.sqrt (4*p) : ℝ) := by exact_mod_cast h
    nlinarith

theorem andrica_iff_integer : Andrica ↔ IntegerAndrica :=
  ⟨fun h p q hc => (sqrt_gap_iff hc.1 q).mp (h p q hc),
    fun h p q hc => (sqrt_gap_iff hc.1 q).mpr (h p q hc)⟩

theorem andrica_failure_iff_closed : ¬Andrica ↔ ∃ n, 1 < n ∧ HasseClosed n :=
  (not_congr andrica_iff_integer).trans failure_iff_closed

theorem upper_floor (hp : p.Prime) : ⌊(Real.sqrt p + 1)^2⌋₊ = upper p := by
  apply (Nat.floor_eq_iff (sq_nonneg _)).mpr
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  obtain ⟨h₁, h₂⟩ := strict_sqrt_bounds hp
  unfold upper
  push_cast
  constructor <;> nlinarith

theorem hasseOrder_iff (hp : p.Prime) :
    HasseOrder p m ↔ (Real.sqrt p - 1)^2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ (Real.sqrt p + 1)^2 := by
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  obtain ⟨h₁, h₂⟩ := strict_sqrt_bounds hp
  have hpos : 0 < (Real.sqrt p - 1)^2 := by
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hs : 1 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by nlinarith)
    exact sq_pos_of_pos (sub_pos.mpr hs)
  rw [← Nat.le_floor_iff (sq_nonneg _), upper_floor hp]
  constructor
  · rintro ⟨_, hu, hl⟩
    have h : (p : ℝ)+1 ≤ (m : ℝ)+(Nat.sqrt (4*p) : ℝ) := by exact_mod_cast hl
    exact ⟨by nlinarith, hu⟩
  · rintro ⟨hl, hu⟩
    refine ⟨by exact_mod_cast hpos.trans_le hl, hu, ?_⟩
    by_contra! h
    have h' : (m : ℝ)+(Nat.sqrt (4*p) : ℝ)+1 ≤ (p : ℝ)+1 := by
      exact_mod_cast Nat.succ_le_of_lt h
    nlinarith

theorem strict_gap_iff (hp : p.Prime) (q : ℕ) :
    1 < Real.sqrt q - Real.sqrt p ↔ upper p < q := by
  rw [lt_sub_iff_add_lt, Real.lt_sqrt (by positivity)]
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  obtain ⟨h₁, h₂⟩ := strict_sqrt_bounds hp
  unfold upper
  constructor
  · intro h
    by_contra! hl
    have hcast : (q : ℝ) ≤ (p : ℝ)+1+(Nat.sqrt (4*p) : ℝ) := by exact_mod_cast hl
    nlinarith
  · intro h
    have hcast : (p : ℝ)+1+(Nat.sqrt (4*p) : ℝ)+1 ≤ (q : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    nlinarith

theorem strict_gap_iff_closed (h : Consecutive p q) :
    1 < Real.sqrt q - Real.sqrt p ↔ ∃ n, 1 < n ∧ LargestPrime p n ∧ HasseClosed n :=
  (strict_gap_iff h.1 q).trans (gap_iff_closed h)

end EDSBridge
