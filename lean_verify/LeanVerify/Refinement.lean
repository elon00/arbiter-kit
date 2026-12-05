import LeanVerify.Correctness
namespace LeanVerify
def arbiter_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (arbiter_kitMint arbiter_kitInit 2 (2 * arbiter_kitUnitCostWei)).isSome = true := by decide
example : arbiter_kitMint { arbiter_kitInit with locked := 2 } 1 arbiter_kitUnitCostWei = none := by decide
example : arbiter_kitAcceptOwner arbiter_kitInit 0 = none := by decide
end LeanVerify
