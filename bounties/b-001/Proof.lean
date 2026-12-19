import TokenSwap

open TokenSwap

private theorem b001DepositKey {A B T a b m : Nat}
    (hA : m * A ≤ a * T) (hB : m * B ≤ b * T) :
    A * B * (T + m) ^ 2 ≤ (A + a) * (B + b) * T ^ 2 := by
  have h1 : (T + m) * A ≤ T * (A + a) := by
    calc (T + m) * A = T * A + m * A := Nat.add_mul T m A
      _ ≤ T * A + a * T := Nat.add_le_add_left hA _
      _ = T * (A + a) := by rw [Nat.mul_add, Nat.mul_comm T a]
  have h2 : (T + m) * B ≤ T * (B + b) := by
    calc (T + m) * B = T * B + m * B := Nat.add_mul T m B
      _ ≤ T * B + b * T := Nat.add_le_add_left hB _
      _ = T * (B + b) := by rw [Nat.mul_add, Nat.mul_comm T b]
  have h := Nat.mul_le_mul h1 h2
  calc A * B * (T + m) ^ 2 = ((T + m) * A) * ((T + m) * B) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    _ ≤ (T * (A + a)) * (T * (B + b)) := h
    _ = (A + a) * (B + b) * T ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl

private theorem b001WithdrawKey {A B T a b m : Nat}
    (hA : a * T ≤ m * A) (hB : b * T ≤ m * B) :
    A * B * (T - m) ^ 2 ≤ (A - a) * (B - b) * T ^ 2 := by
  have h1 : A * (T - m) ≤ (A - a) * T := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm A m]
    exact Nat.sub_le_sub_left hA (A * T)
  have h2 : B * (T - m) ≤ (B - b) * T := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm B m]
    exact Nat.sub_le_sub_left hB (B * T)
  have h := Nat.mul_le_mul h1 h2
  calc A * B * (T - m) ^ 2 = (A * (T - m)) * (B * (T - m)) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    _ ≤ ((A - a) * T) * ((B - b) * T) := h
    _ = (A - a) * (B - b) * T ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
      simp only [Pool.effectiveA, Pool.effectiveB] at *
      unfold depositLiquidity depositAndMint at h
      ok_facts h
      all_goals try subst pool'
      case inl =>
        have hmA : min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) *
              (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) *
            (pool.vaultA - pool.owedA) ≤ amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) :=
          Nat.le_trans (Nat.mul_le_mul (Nat.min_le_left _ _) (Nat.le_refl _)) (Nat.div_mul_le_self _ _)
        have hmB : min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) *
              (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) *
            (pool.vaultB - pool.owedB) ≤
            amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) *
              (pool.lpSupply + MINIMUM_LIQUIDITY) :=
          Nat.le_trans (Nat.mul_le_mul (Nat.min_le_right _ _) (Nat.le_refl _)) (Nat.div_mul_le_self _ _)
        generalize amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) = bRequired at *
        have hvA : pool.vaultA + amountA - pool.owedA = (pool.vaultA - pool.owedA) + amountA := by
          have hle := hp.owedA_le
          omega
        have hvB : pool.vaultB + bRequired - pool.owedB = (pool.vaultB - pool.owedB) + bRequired := by
          have hle := hp.owedB_le
          omega
        rw [hvA, hvB]
        have hT : pool.lpSupply + min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) /
              (pool.vaultA - pool.owedA))
            (bRequired * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) +
            MINIMUM_LIQUIDITY = (pool.lpSupply + MINIMUM_LIQUIDITY) +
            min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (bRequired * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) := by
          omega
        rw [hT]
        exact b001DepositKey hmA hmB
      case inr =>
        have hmA : min (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) *
              (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) *
            (pool.vaultA - pool.owedA) ≤
            amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) *
              (pool.lpSupply + MINIMUM_LIQUIDITY) :=
          Nat.le_trans (Nat.mul_le_mul (Nat.min_le_left _ _) (Nat.le_refl _)) (Nat.div_mul_le_self _ _)
        have hmB : min (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) *
              (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) *
            (pool.vaultB - pool.owedB) ≤ amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) :=
          Nat.le_trans (Nat.mul_le_mul (Nat.min_le_right _ _) (Nat.le_refl _)) (Nat.div_mul_le_self _ _)
        generalize amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) = aRequired at *
        have hvA : pool.vaultA + aRequired - pool.owedA = (pool.vaultA - pool.owedA) + aRequired := by
          have hle := hp.owedA_le
          omega
        have hvB : pool.vaultB + amountB - pool.owedB = (pool.vaultB - pool.owedB) + amountB := by
          have hle := hp.owedB_le
          omega
        rw [hvA, hvB]
        have hT : pool.lpSupply + min (aRequired * (pool.lpSupply + MINIMUM_LIQUIDITY) /
              (pool.vaultA - pool.owedA))
            (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) +
            MINIMUM_LIQUIDITY = (pool.lpSupply + MINIMUM_LIQUIDITY) +
            min (aRequired * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) := by
          omega
        rw [hT]
        exact b001DepositKey hmA hmB
  | withdraw w w' amount minimumA minimumB h =>
      simp only [Pool.effectiveA, Pool.effectiveB] at *
      unfold withdrawLiquidity burnAndWithdraw at h
      ok_facts h
      try subst pool'
      have hltA := withdrawShare_lt amount (pool.vaultA - pool.owedA) pool.lpSupply
        hp.effectiveA_pos (by omega)
      have hltB := withdrawShare_lt amount (pool.vaultB - pool.owedB) pool.lpSupply
        hp.effectiveB_pos (by omega)
      have houtA : amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY) *
          (pool.lpSupply + MINIMUM_LIQUIDITY) ≤ amount * (pool.vaultA - pool.owedA) :=
        Nat.div_mul_le_self _ _
      have houtB : amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY) *
          (pool.lpSupply + MINIMUM_LIQUIDITY) ≤ amount * (pool.vaultB - pool.owedB) :=
        Nat.div_mul_le_self _ _
      generalize amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY) = outA at *
      generalize amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY) = outB at *
      have hvA : pool.vaultA - outA - pool.owedA = (pool.vaultA - pool.owedA) - outA := by
        have hle := hp.owedA_le
        omega
      have hvB : pool.vaultB - outB - pool.owedB = (pool.vaultB - pool.owedB) - outB := by
        have hle := hp.owedB_le
        omega
      rw [hvA, hvB]
      have hT : pool.lpSupply - amount + MINIMUM_LIQUIDITY =
          (pool.lpSupply + MINIMUM_LIQUIDITY) - amount := by omega
      rw [hT]
      exact b001WithdrawKey houtA houtB
  | swap w w' inputIsA input minimumOutput h =>
      unfold swapTokens at h
      ok_facts h
      all_goals try subst pool'
      all_goals simp only [Pool.effectiveA, Pool.effectiveB] at *
      all_goals
        apply Nat.mul_le_mul_right
        first | assumption | omega
  | claim w w' h =>
      unfold claimAdminFees at h
      ok_facts h
      all_goals try subst pool'
      all_goals simp only [Pool.effectiveA, Pool.effectiveB] at *
      all_goals
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul <;> omega
