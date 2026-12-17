module
public import Andrica

/-! Arithmetic deductions from assumptions on local denominator sequences.
All geometric inputs are explicit hypotheses. -/
@[expose] public section
namespace EDSBridge

variable {p n m k b : ℕ} {B : ℕ → ℕ} {F : (ℕ → ℕ) → Prop}

def Covers (p n : ℕ) : Prop := ∀ m, HasseOrder p m → m ∣ n

/-- The strict dyadic inequality needed only at order 4, depth 1. -/
def ExtraTwo (B : ℕ → ℕ) : Prop :=
  (B 4).factorization 2 = 1 →
  ∀ k : ℕ, k ≠ 0 → 2 ∣ k →
    (B 4).factorization 2 + k.factorization 2 < (B (4*k)).factorization 2

/-- Local data provided in the application by good reduction, Hasse,
and formal group lifting. -/
def LocalInput (B : ℕ → ℕ) (p : ℕ) : Prop :=
  Lifts B p ∧ ∃ m, HasseOrder p m ∧ p ∣ B m ∧ (p = 2 → m = 4 → ExtraTwo B)

/-- Mathematical target for the lower bound and sharpness statements. -/
noncomputable def depth (p n : ℕ) : ℕ := by
  classical
  exact if Covers p n then
    (if p = 2 ∧ n.factorization 2 = 2 then 1 else n.factorization p)
    else 0

theorem covers_prime (hp : p.Prime) (hc : Covers p n) : p ∣ n := by
  have h : 0 < Nat.sqrt (4*p) := Nat.sqrt_pos.mpr (Nat.mul_pos (by decide) hp.pos)
  exact hc p ⟨hp.pos, by unfold upper; omega, by omega⟩

theorem upper_two : upper 2 = 5 := by
  unfold upper
  rw [← (show 2 = Nat.sqrt (4*2) from Nat.eq_sqrt'.mpr (by decide))]

theorem covers_four (hc : Covers 2 n) : 4 ∣ n :=
  hc 4 ⟨by decide, by rw [upper_two]; decide, by omega⟩

theorem four_depth : Nat.factorization 4 2 = 2 :=
  Nat.factorization_pow_self (n := 2) Nat.prime_two

theorem eight_dvd_iff (hn : n ≠ 0) : 8 ∣ n ↔ 3 ≤ n.factorization 2 :=
  Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) hn

theorem four_dvd_iff (hn : n ≠ 0) : 4 ∣ n ↔ 2 ≤ n.factorization 2 :=
  Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hn

theorem upper_lt_square (hp : 3 ≤ p) : upper p < p^2 := by
  have h : Nat.sqrt (4*p) < p+1 := Nat.sqrt_lt'.mpr (by nlinarith)
  unfold upper
  nlinarith

theorem hasse_multiplicity (hp : p.Prime) (hm : HasseOrder p m) :
    m.factorization p ≤ 1 ∨ (p = 2 ∧ m = 4) := by
  by_cases hh : m.factorization p ≤ 1
  · exact Or.inl hh
  have hd := (hp.pow_dvd_iff_le_factorization hm.1.ne').mpr (show 2 ≤ m.factorization p by omega)
  have hle := Nat.le_of_dvd hm.1 hd
  have hlog := hm.2.1
  have h2 : p = 2 := by
    by_contra hg
    have := hp.two_le
    have := upper_lt_square (show 3 ≤ p by omega)
    omega
  subst p
  rw [upper_two] at hlog
  right
  change 4 ∣ m at hd
  exact ⟨rfl, by omega⟩

theorem dyadic_lower (hB : Nonzero B) (hn : n ≠ 0) (hd : 4 ∣ n)
    (hl : Lifts B 2) (hit : 2 ∣ B 4) (he : ExtraTwo B) :
    (if n.factorization 2 = 2 then 1 else n.factorization 2) ≤ (B n).factorization 2 := by
  obtain ⟨k, rfl⟩ := hd
  have hk := right_ne_zero_of_mul hn
  have hg := Nat.prime_two.factorization_pos_of_dvd (hB 4 (by decide)) hit
  have hu := hl 4 k (by decide) hk hit
  rw [Nat.factorization_mul (by decide) hk, Finsupp.add_apply, four_depth]
  split
  · omega
  · by_cases h1 : (B 4).factorization 2 = 1
    · have hv : 2 ∣ k := Nat.dvd_of_factorization_pos (by omega)
      have := he h1 k hk hv
      omega
    · omega

theorem depth_lower (hB : Nonzero B) (hn : n ≠ 0) (hp : p.Prime)
    (h : LocalInput B p) : depth p n ≤ (B n).factorization p := by
  classical
  unfold depth
  split
  · rename_i hc
    obtain ⟨hl, m, hm, hit, he⟩ := h
    have hd := hc m hm
    rcases hasse_multiplicity hp hm with hsmall | ⟨rfl, rfl⟩
    · have := valuation_from_hit hB hp hn hl hd hit
      split
      · rename_i h
        obtain ⟨rfl, _⟩ := h
        omega
      · omega
    · simpa only [true_and, eq_self_iff_true] using dyadic_lower hB hn hd hl hit (he rfl rfl)
  · exact Nat.zero_le _

theorem depth_le (p n : ℕ) : depth p n ≤ n.factorization p := by
  classical
  unfold depth
  split
  · split
    · rename_i h
      obtain ⟨rfl, _⟩ := h
      omega
    · exact le_rfl
  · exact Nat.zero_le _

theorem closed_depth (hc : HasseClosed n) (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    depth p n = n.factorization p := by
  classical
  unfold depth
  rw [ite_eq_left (show Covers p n from hc p hp hd), ite_eq_right]
  rintro ⟨rfl, hv⟩
  have := (eight_dvd_iff hn).mp (eight_dvd_of_even hc hd)
  omega

theorem closed_dvd (hc : HasseClosed n) (hn : n ≠ 0) (hB : Nonzero B)
    (localData : ∀ p : ℕ, p.Prime → p ∣ n → LocalInput B p) : n ∣ B n := by
  apply (Nat.factorization_prime_le_iff_dvd hn (hB n hn)).mp
  intro p hp
  by_cases hd : p ∣ n
  · rw [← closed_depth hc hn hp hd]
    exact depth_lower hB hn hp (localData _ hp hd)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

/-- Existence of geometric test objects for the converse is a separate input.
The chosen sequence may depend on p, m and n. -/
def Detects (F : (ℕ → ℕ) → Prop) (p n : ℕ) : Prop :=
  ∀ m, HasseOrder p m → 1 < m → ∃ B, F B ∧ (p ∣ B n → m ∣ n)

theorem universal_iff_closed (hn : n ≠ 0)
    (inputs : ∀ B, F B → Nonzero B ∧ ∀ p : ℕ, p.Prime → p ∣ n → LocalInput B p)
    (tests : ∀ p : ℕ, p.Prime → p ∣ n → Detects F p n) :
    (∀ B, F B → n ∣ B n) ↔ HasseClosed n := by
  constructor
  · intro h p hp hd m hm
    by_cases h1 : 1 < m
    · obtain ⟨B, hF, ht⟩ := tests p hp hd m hm h1
      exact ht (dvd_trans hd (h B hF))
    · have hm0 := hm.1
      have : m = 1 := by omega
      rw [this]
      exact one_dvd _
  · intro hc B hF
    exact closed_dvd hc hn (inputs B hF).1 (inputs B hF).2

theorem andrica_failure_iff_universal (family : ℕ → (ℕ → ℕ) → Prop)
    (inputs : ∀ n : ℕ, 1 < n → ∀ B, family n B → Nonzero B ∧
      ∀ p : ℕ, p.Prime → p ∣ n → LocalInput B p)
    (tests : ∀ n : ℕ, 1 < n → ∀ p : ℕ, p.Prime → p ∣ n → Detects (family n) p n) :
    ¬Andrica ↔ ∃ n : ℕ, 1 < n ∧ ∀ B, family n B → n ∣ B n := by
  rw [andrica_failure_iff_closed]
  exact exists_congr fun n => and_congr_right fun hn =>
    (universal_iff_closed (by omega : n ≠ 0) (inputs n hn) (tests n hn)).symm


/-- A sequence with prescribed initial valuation and equality on lifting
from d to n. In the dyadic case the input is needed only for one parity
of the multiplier when the initial depth is one. -/
def ExactLift (F : (ℕ → ℕ) → Prop) (p n d e : ℕ) : Prop :=
  ∃ B, F B ∧ (B d).factorization p = e ∧
    ∀ k, n = d*k → (B n).factorization p = (B d).factorization p + k.factorization p

/-- Local realizability assumptions needed to attain the lower bound. -/
def SharpTests (F : (ℕ → ℕ) → Prop) (p n : ℕ) : Prop :=
  Detects F p n ∧ (Covers p n →
    (p ≠ 2 → ExactLift F p n p 1) ∧
    (p = 2 → ExactLift F 2 n 4 (if n.factorization 2 = 2 then 1 else 2)))

theorem depth_witness (hn : n ≠ 0) (hp : p.Prime) (ht : SharpTests F p n) :
    ∃ B, F B ∧ (B n).factorization p = depth p n := by
  classical
  unfold depth
  split
  · rename_i hc
    by_cases hp2 : p = 2
    · subst p
      obtain ⟨B, hF, he, hl⟩ := (ht.2 hc).2 rfl
      refine ⟨B, hF, ?_⟩
      obtain ⟨k, hk⟩ := covers_four hc
      rw [hl k hk, he]
      have hv : n.factorization 2 = 2 + k.factorization 2 := by
        subst n
        rw [Nat.factorization_mul (by decide) (right_ne_zero_of_mul hn),
          Finsupp.add_apply, four_depth]
      split_ifs <;> omega
    · obtain ⟨B, hF, he, hl⟩ := (ht.2 hc).1 hp2
      refine ⟨B, hF, ?_⟩
      obtain ⟨k, hk⟩ := covers_prime hp hc
      rw [hl k hk, he]
      subst n
      rw [Nat.factorization_mul hp.ne_zero (right_ne_zero_of_mul hn),
        Finsupp.add_apply, Finsupp.add_apply, hp.factorization_self]
      simp [hp2]
  · rename_i h
    unfold Covers at h
    push Not at h
    obtain ⟨m, hm, hmn⟩ := h
    have hm1 : 1 < m := by
      have := hm.1
      by_contra! hle
      have hm' : m = 1 := by omega
      exact hmn (hm' ▸ one_dvd n)
    obtain ⟨B, hF, hd⟩ := ht.1 m hm hm1
    exact ⟨B, hF, Nat.factorization_eq_zero_of_not_dvd (fun h => hmn (hd h))⟩

theorem least_depth (hn : n ≠ 0) (hp : p.Prime)
    (inputs : ∀ B, F B → Nonzero B ∧ LocalInput B p) (ht : SharpTests F p n) :
    IsLeast {v | ∃ B, F B ∧ (B n).factorization p = v} (depth p n) := by
  refine ⟨depth_witness hn hp ht, ?_⟩
  rintro _ ⟨B, hF, rfl⟩
  exact depth_lower (inputs B hF).1 hn hp (inputs B hF).2

theorem depth_two_iff (hn : n ≠ 0) (hp : p.Prime) :
    2 ≤ depth p n ↔ Covers p n ∧ p^2 ∣ n ∧ (p = 2 → 8 ∣ n) := by
  classical
  rw [hp.pow_dvd_iff_le_factorization hn, eight_dvd_iff hn]
  unfold depth
  by_cases hc : Covers p n
  · simp only [hc, ↓reduceIte, true_and]
    by_cases h : p = 2
    · subst p
      split <;> omega
    · simp [h]
  · simp [hc]

theorem square_local_iff (hn : n ≠ 0) (hp : p.Prime)
    (inputs : ∀ B, F B → Nonzero B ∧ LocalInput B p) (ht : SharpTests F p n) :
    (∀ B, F B → p^2 ∣ B n) ↔ Covers p n ∧ p^2 ∣ n ∧ (p = 2 → 8 ∣ n) := by
  rw [← depth_two_iff hn hp]
  constructor
  · intro h
    obtain ⟨B, hF, he⟩ := depth_witness hn hp ht
    rw [← he]
    exact (hp.pow_dvd_iff_le_factorization ((inputs B hF).1 n hn)).mp (h B hF)
  · intro h B hF
    obtain ⟨hB, hl⟩ := inputs B hF
    exact (hp.pow_dvd_iff_le_factorization (hB n hn)).mpr
      (h.trans (depth_lower hB hn hp hl))

/-- Assembly of squares, independent of the denominator setting. -/
theorem square_of_prime_squares {D : ℕ} (hb : Squarefree b) (hD : D ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ b → p^2 ∣ D) : b^2 ∣ D := by
  rw [sq]
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hb.ne_zero hb.ne_zero) hD).mp
  intro p hp
  rw [Nat.factorization_mul hb.ne_zero hb.ne_zero, Finsupp.add_apply]
  by_cases hd : p ∣ b
  · have := (hp.pow_dvd_iff_le_factorization hD).mp (h p hp hd)
    have := hb.natFactorization_le_one p
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

/-- All sequences coming from members of the family good at p. -/
def GoodAt {ι : Type*} (den : ι → ℕ → ℕ) (bad : ι → ℕ) (p : ℕ) (B : ℕ → ℕ) : Prop :=
  ∃ i, ¬p ∣ bad i ∧ den i = B

theorem square_universal_iff {ι : Type*} (den : ι → ℕ → ℕ) (bad : ι → ℕ)
    (hn : n ≠ 0) (hb : Squarefree b) (nonzero : ∀ i, Nonzero (den i))
    (bad_pos : ∀ i, bad i ≠ 0)
    (inputs : ∀ p : ℕ, p.Prime → p ∣ b → ∀ i, ¬p ∣ bad i → LocalInput (den i) p)
    (tests : ∀ p : ℕ, p.Prime → p ∣ b → SharpTests (GoodAt den bad p) p n) :
    (∀ i, (b / b.gcd (bad i))^2 ∣ den i n) ↔
    (∀ p : ℕ, p.Prime → p ∣ b → Covers p n) ∧ b^2 ∣ n ∧ (2 ∣ b → 8 ∣ n) := by
  have hloc : ∀ p : ℕ, p.Prime → p ∣ b →
      ((∀ B, GoodAt den bad p B → p^2 ∣ B n) ↔
        Covers p n ∧ p^2 ∣ n ∧ (p = 2 → 8 ∣ n)) := by
    intro p hp hd
    refine square_local_iff hn hp ?_ (tests p hp hd)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨nonzero i, inputs _ hp hd i hi⟩
  constructor
  · intro h
    have hh : ∀ p : ℕ, p.Prime → p ∣ b →
        Covers p n ∧ p^2 ∣ n ∧ (p = 2 → 8 ∣ n) := by
      intro p hp hd
      apply (hloc p hp hd).mp
      rintro _ ⟨i, hi, rfl⟩
      have hdiv : p ∣ b / b.gcd (bad i) := by
        have hg := Nat.gcd_dvd_left b (bad i)
        have hmul : p ∣ b.gcd (bad i) * (b / b.gcd (bad i)) := by
          rwa [Nat.mul_div_cancel' hg]
        exact (hp.dvd_mul.mp hmul).resolve_left
          (fun hpg => hi (dvd_trans hpg (Nat.gcd_dvd_right _ _)))
      exact dvd_trans (pow_dvd_pow_of_dvd hdiv 2) (h i)
    exact ⟨fun p hp hd => (hh p hp hd).1,
      square_of_prime_squares hb hn (fun p hp hd => (hh p hp hd).2.1),
      fun hd => (hh _ Nat.prime_two hd).2.2 rfl⟩
  · rintro ⟨hc, hbn, h8⟩ i
    obtain ⟨hs, hd, hcop⟩ := remove_bad_primes hb (bad_pos i)
    apply square_of_prime_squares hs (nonzero i n hn)
    intro p hp hpd
    have hpb := dvd_trans hpd hd
    have hg := hp.coprime_iff_not_dvd.mp (hcop.of_dvd_left hpd)
    exact (hloc _ hp hpb).mpr
      ⟨hc p hp hpb, dvd_trans (pow_dvd_pow_of_dvd hpb 2) hbn,
       fun h => h8 (h ▸ hpb)⟩ (den i) ⟨i, hg, rfl⟩

end EDSBridge
