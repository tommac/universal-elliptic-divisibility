module
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! Finite local-to-global divisibility for positive-index denominator
sequences. Positivity, reduction orders, and the local valuation inequalities
are hypotheses. No elliptic curve or asymptotic counting theorem is assumed
to have been formalized. All indices and sequence values are natural numbers.
-/
@[expose] public section
namespace EDSBridge

open UniqueFactorizationMonoid

variable {B : ℕ → ℕ} {p n d k m h b N z r u : ℕ}

/-- No condition is imposed on the index zero. -/
def Nonzero (B : ℕ → ℕ) : Prop := ∀ d, d ≠ 0 → B d ≠ 0

/-- Multiples of a local order land in the denominator kernel. -/
def Hits (B : ℕ → ℕ) (p m : ℕ) : Prop :=
  ∀ d, d ≠ 0 → m ∣ d → p ∣ B d

/-- The lifting inequality at a single prime p. For prime p, the exponent
n.factorization p is the usual p-adic valuation of a nonzero n. -/
def Lifts (B : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ d k, d ≠ 0 → k ≠ 0 → p ∣ B d →
    (B d).factorization p + k.factorization p ≤ (B (d*k)).factorization p

/-- One multiplication by p raises the valuation by at least one. -/
def PrimeStep (B : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ d, d ≠ 0 → p ∣ B d →
    (B d).factorization p + 1 ≤ (B (d*p)).factorization p

/-- A prime-to-p order dividing n, which may vary with p and B. -/
def GoodOrder (B : ℕ → ℕ) (p n : ℕ) : Prop :=
  ∃ m, m ∣ n ∧ p.Coprime m ∧ Hits B p m

theorem valuation_eq (hp : p.Prime) (n : ℕ) :
    n.factorization p = padicValNat p n := Nat.factorization_def n hp

/-- Any prime-to-p order dividing n also divides the index after deleting
the full p-power from n. -/
theorem order_dvd_prime_free (hp : p.Prime) (hm : m ∣ n) (hc : p.Coprime m) :
    m ∣ n / p ^ n.factorization p :=
  Nat.dvd_ordCompl_of_dvd_not_dvd hm (hp.coprime_iff_not_dvd.mp hc)

theorem prime_free_hit (hp : p.Prime) (hn : n ≠ 0) (ho : GoodOrder B p n) :
    p ∣ B (n / p ^ n.factorization p) := by
  obtain ⟨m, hm, hc, hit⟩ := ho
  exact hit _ (Nat.ordCompl_pos p hn).ne' (order_dvd_prime_free hp hm hc)

theorem prime_step_of_lifts (hp : p.Prime) (hl : Lifts B p) : PrimeStep B p := by
  intro d hd hit
  simpa only [hp.factorization_self] using hl d p hd hp.ne_zero hit

theorem lift_prime_power (hB : Nonzero B) (hp : p.Prime) (hs : PrimeStep B p)
    (hd : d ≠ 0) (hit : p ∣ B d) (e : ℕ) :
    (B d).factorization p + e ≤ (B (d*p^e)).factorization p := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hd' := mul_ne_zero hd (pow_ne_zero e hp.ne_zero)
    have hit' : p ∣ B (d*p^e) := by
      apply Nat.dvd_of_factorization_pos
      have hv := hp.factorization_pos_of_dvd (hB d hd) hit
      omega
    have h := hs _ hd' hit'
    rw [pow_succ, ← mul_assoc]
    omega

/-- Prime-to-p multiplication need only preserve a lower bound on
the valuation, and only when a hit has already occurred. -/
theorem lifts_of_prime_step (hB : Nonzero B) (hp : p.Prime) (hs : PrimeStep B p)
    (preserve : ∀ d k, d ≠ 0 → k ≠ 0 → ¬p ∣ k → p ∣ B d →
      (B d).factorization p ≤ (B (d*k)).factorization p) :
    Lifts B p := by
  intro d k hd hk hit
  let u := k / p ^ k.factorization p
  have hu : u ≠ 0 := (Nat.ordCompl_pos p hk).ne'
  have h := preserve d u hd hu (Nat.not_dvd_ordCompl hp hk) hit
  have hit' : p ∣ B (d*u) := by
    apply Nat.dvd_of_factorization_pos
    exact (hp.factorization_pos_of_dvd (hB d hd) hit).trans_le h |>.ne'
  have hl := lift_prime_power hB hp hs (mul_ne_zero hd hu) hit' (k.factorization p)
  have hf : u * p ^ k.factorization p = k := (mul_comm _ _).trans
    (Nat.ordProj_mul_ordCompl_eq_self k p)
  rw [mul_assoc, hf] at hl
  exact (Nat.add_le_add_right h _).trans hl

/-- When an order coprime to p exists, the single-prime recurrence
suffices by starting at the prime-free index. -/
theorem valuation_from_order_step (hB : Nonzero B) (hp : p.Prime) (hn : n ≠ 0)
    (hs : PrimeStep B p) (ho : GoodOrder B p n) :
    n.factorization p + 1 ≤ (B n).factorization p := by
  have hit := prime_free_hit hp hn ho
  have hd := (Nat.ordCompl_pos p hn).ne'
  have hv := hp.factorization_pos_of_dvd (hB _ hd) hit
  have hl := lift_prime_power hB hp hs hd hit (n.factorization p)
  rw [mul_comm _ (p ^ n.factorization p), Nat.ordProj_mul_ordCompl_eq_self] at hl
  omega

/-- A hit at d dividing n may lose at most the p-part of d. -/
theorem valuation_from_hit (hB : Nonzero B) (hp : p.Prime) (hn : n ≠ 0)
    (hl : Lifts B p) (hd : d ∣ n) (hit : p ∣ B d) :
    n.factorization p + 1 ≤ d.factorization p + (B n).factorization p := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 := left_ne_zero_of_mul hn
  have hk0 := right_ne_zero_of_mul hn
  have h₁ := hl d k hd0 hk0 hit
  have h₂ := hp.factorization_pos_of_dvd (hB d hd0) hit
  rw [Nat.factorization_mul hd0 hk0, Finsupp.add_apply]
  omega

/-- The full extra valuation at a prime with a prime-to-p order. -/
theorem valuation_from_order (hB : Nonzero B) (hp : p.Prime) (hn : n ≠ 0)
    (hl : Lifts B p) (ho : GoodOrder B p n) :
    n.factorization p + 1 ≤ (B n).factorization p := by
  have h := valuation_from_hit hB hp hn hl (Nat.ordCompl_dvd n p)
    (prime_free_hit hp hn ho)
  rwa [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_ordCompl hp hn), zero_add] at h

theorem assemble_radical {D : ℕ} (hn : n ≠ 0) (hD : D ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → p ∣ n → n.factorization p + 1 ≤ D.factorization p) :
    n * radical n ∣ D := by
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hn radical_ne_zero) hD).mp
  intro p hp
  rw [Nat.factorization_mul hn radical_ne_zero, Finsupp.add_apply]
  by_cases hd : p ∣ n
  · exact (Nat.add_le_add_left (squarefree_radical.natFactorization_le_one p) _).trans
      (hv p hp hd)
  · have hr : ¬p ∣ radical n := fun h => hd (dvd_trans h radical_dvd_self)
    rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.factorization_eq_zero_of_not_dvd hr]
    exact Nat.zero_le _

theorem nrad_dvd (hB : Nonzero B) (hn : n ≠ 0)
    (order : ∀ p : ℕ, p.Prime → p ∣ n → GoodOrder B p n)
    (lift : ∀ p : ℕ, p.Prime → p ∣ n → Lifts B p) :
    n * radical n ∣ B n :=
  assemble_radical hn (hB n hn) fun p hp hd =>
    valuation_from_order hB hp hn (lift p hp hd) (order p hp hd)

theorem nrad_dvd_step (hB : Nonzero B) (hn : n ≠ 0)
    (order : ∀ p : ℕ, p.Prime → p ∣ n → GoodOrder B p n)
    (step : ∀ p : ℕ, p.Prime → p ∣ n → PrimeStep B p) :
    n * radical n ∣ B n :=
  assemble_radical hn (hB n hn) fun p hp hd =>
    valuation_from_order_step hB hp hn (step p hp hd) (order p hp hd)

/-- A single h can clear the loss at all exceptional primes. At those
primes a hit at h suffices, even if their local orders contain p. -/
theorem nrad_dvd_with_factor (hB : Nonzero B) (hn : n ≠ 0) (hh : h ∣ n)
    (order : ∀ p : ℕ, p.Prime → p ∣ n → GoodOrder B p n ∨ p ∣ B h)
    (lift : ∀ p : ℕ, p.Prime → p ∣ n → Lifts B p) :
    n * radical n ∣ h * B n := by
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hn (zero_dvd_iff.mp hh)
  apply assemble_radical hn (mul_ne_zero hh0 (hB n hn))
  intro p hp hd
  rw [Nat.factorization_mul hh0 (hB n hn), Finsupp.add_apply]
  rcases order p hp hd with ho | hit
  · exact (valuation_from_order hB hp hn (lift p hp hd) ho).trans (Nat.le_add_left _ _)
  · exact valuation_from_hit hB hp hn (lift p hp hd) hh hit

/-- The good orders and lifting assumptions need only be supplied on b. -/
theorem square_dvd_step (hB : Nonzero B) (hn : n ≠ 0) (hb : Squarefree b) (hbn : b ∣ n)
    (order : ∀ p : ℕ, p.Prime → p ∣ b → GoodOrder B p n)
    (step : ∀ p : ℕ, p.Prime → p ∣ b → PrimeStep B p) :
    b^2 ∣ B n := by
  rw [sq]
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hb.ne_zero hb.ne_zero) (hB n hn)).mp
  intro p hp
  rw [Nat.factorization_mul hb.ne_zero hb.ne_zero, Finsupp.add_apply]
  by_cases hd : p ∣ b
  · have h₁ := valuation_from_order_step hB hp hn (step p hp hd) (order p hp hd)
    have h₂ := hp.factorization_pos_of_dvd hn (dvd_trans hd hbn)
    have h₃ := hb.natFactorization_le_one p
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

theorem square_dvd (hB : Nonzero B) (hn : n ≠ 0) (hb : Squarefree b) (hbn : b ∣ n)
    (order : ∀ p : ℕ, p.Prime → p ∣ b → GoodOrder B p n)
    (lift : ∀ p : ℕ, p.Prime → p ∣ b → Lifts B p) :
    b^2 ∣ B n :=
  square_dvd_step hB hn hb hbn order fun p hp hd => prime_step_of_lifts hp (lift p hp hd)

theorem remove_bad_primes (hb : Squarefree b) (hN : N ≠ 0) :
    Squarefree (b / b.gcd N) ∧ b / b.gcd N ∣ b ∧ (b / b.gcd N).Coprime N := by
  have hd := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left b N)
  exact ⟨hb.squarefree_of_dvd hd, hd, Nat.coprime_div_gcd_of_squarefree hb hN⟩

theorem square_dvd_after_removal_step (hB : Nonzero B) (hn : n ≠ 0) (hb : Squarefree b)
    (hbn : b ∣ n) (hN : N ≠ 0)
    (order : ∀ p : ℕ, p.Prime → p ∣ b → ¬p ∣ N → GoodOrder B p n)
    (step : ∀ p : ℕ, p.Prime → p ∣ b → ¬p ∣ N → PrimeStep B p) :
    (b / b.gcd N)^2 ∣ B n := by
  obtain ⟨hs, hd, hc⟩ := remove_bad_primes hb hN
  apply square_dvd_step hB hn hs (dvd_trans hd hbn)
  · exact fun p hp h => order p hp (dvd_trans h hd)
      (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left h))
  · exact fun p hp h => step p hp (dvd_trans h hd)
      (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left h))

theorem square_dvd_after_removal (hB : Nonzero B) (hn : n ≠ 0) (hb : Squarefree b)
    (hbn : b ∣ n) (hN : N ≠ 0)
    (order : ∀ p : ℕ, p.Prime → p ∣ b → ¬p ∣ N → GoodOrder B p n)
    (lift : ∀ p : ℕ, p.Prime → p ∣ b → ¬p ∣ N → Lifts B p) :
    (b / b.gcd N)^2 ∣ B n :=
  square_dvd_after_removal_step hB hn hb hbn hN order fun p hp hd hx =>
    prime_step_of_lifts hp (lift p hp hd hx)

/-- The cutoff z is an integer, e.g. the floor of a real parameter. -/
def J (z : ℕ) : ℕ := (Finset.Icc 1 z).lcm id

theorem J_ne_zero (z : ℕ) : J z ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro x hx
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hx).1

theorem small_dvd_J (hu : 0 < u) (hz : u ≤ z) : u ∣ J z :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hu, hz⟩)

theorem smooth_dvd_J (smooth : ∀ q i : ℕ, q.Prime → q^i ∣ m → q^i ≤ z)
    : m ∣ J z := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  exact fun q i hq hd => small_dvd_J (pow_pos hq.pos i) (smooth q i hq hd)

theorem order_from_small_cofactor (hp : p.Prime) (hr : p.Coprime r)
    (hu : 0 < u) (hup : u < p) (huz : u ≤ z) (hn : r * J z ∣ n)
    (hit : Hits B p (r*u)) : GoodOrder B p n := by
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu hup)
  exact ⟨r*u, dvd_trans (Nat.mul_dvd_mul (dvd_refl r) (small_dvd_J hu huz)) hn,
    hr.mul_right hc, hit⟩

theorem order_from_successor (hs : p+1 ∣ J z) (hn : J z ∣ n)
    (hit : Hits B p (p+1)) : GoodOrder B p n :=
  ⟨p+1, dvd_trans hs hn, Nat.coprime_self_add_right.mpr (by simp), hit⟩

/-- The successor-order application. Only the primes of b outside N
enter the hypotheses. The set of such primes can depend on the curve. -/
theorem square_dvd_successor (hB : Nonzero B) (hn : n ≠ 0) (hb : Squarefree b)
    (hbn : b ∣ n) (hN : N ≠ 0) (hz : J z ∣ n)
    (localData : ∀ p : ℕ, p.Prime → p ∣ b → ¬p ∣ N →
      p+1 ∣ J z ∧ Hits B p (p+1) ∧ PrimeStep B p) :
    (b / b.gcd N)^2 ∣ B n := by
  apply square_dvd_after_removal_step hB hn hb hbn hN
  · intro p hp hd h
    obtain ⟨hs, hit, _⟩ := localData p hp hd h
    exact order_from_successor hs hz hit
  · exact fun p hp hd h => (localData p hp hd h).2.2

/-- The even-order application, after the geometric estimate has supplied
an order 2u with 0 < u < p and u at most the cutoff z. -/
theorem square_dvd_even_order (hB : Nonzero B) (hn : n ≠ 0) (hb : Squarefree b)
    (hbn : b ∣ n) (hN : N ≠ 0) (hz : 2 * J z ∣ n)
    (localData : ∀ p : ℕ, p.Prime → p ∣ b → ¬p ∣ N →
      2 < p ∧ PrimeStep B p ∧ ∃ u : ℕ, 0 < u ∧ u < p ∧ u ≤ z ∧ Hits B p (2*u)) :
    (b / b.gcd N)^2 ∣ B n := by
  apply square_dvd_after_removal_step hB hn hb hbn hN
  · intro p hp hd h
    obtain ⟨hp2, _, u, hu, hup, huz, hit⟩ := localData p hp hd h
    have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
    exact order_from_small_cofactor hp hc hu hup huz hz hit
  · exact fun p hp hd h => (localData p hp hd h).2.1

/-- A uniform quantifier over any family of sequences, without requiring
common reduction orders or a common set of excluded primes. -/
theorem square_dvd_family {ι : Type*} (den : ι → ℕ → ℕ) (bad : ι → ℕ)
    (hn : n ≠ 0) (hb : Squarefree b) (hbn : b ∣ n)
    (nonzero : ∀ i, Nonzero (den i)) (bad_pos : ∀ i, bad i ≠ 0)
    (localData : ∀ i, ∀ p : ℕ, p.Prime → p ∣ b → ¬p ∣ bad i →
      GoodOrder (den i) p n ∧ PrimeStep (den i) p) :
    ∀ i, (b / b.gcd (bad i))^2 ∣ den i n := by
  intro i
  exact square_dvd_after_removal_step (nonzero i) hn hb hbn (bad_pos i)
    (fun p hp hd h => (localData i p hp hd h).1)
    (fun p hp hd h => (localData i p hp hd h).2)

end EDSBridge
