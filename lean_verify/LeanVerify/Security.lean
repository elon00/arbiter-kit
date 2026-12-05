import LeanVerify.Invariants
namespace LeanVerify
theorem arbiter_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : arbiter_kitMint st amt val = none := by
  simp [arbiter_kitMint, hLock]

theorem arbiter_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * arbiter_kitUnitCostWei) : arbiter_kitMint st amt val = none := by
  unfold arbiter_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem arbiter_kit_zero_owner_rejected (st : ContractState) :
    arbiter_kitAcceptOwner st 0 = none := by
  simp [arbiter_kitAcceptOwner]
end LeanVerify
