import LeanVerify.Security
namespace LeanVerify
theorem arbiter_kit_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : arbiter_kitMint st amt val = some st') :
    st'.totalSupply <= arbiter_kitMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold arbiter_kitMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem arbiter_kit_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : arbiter_kitMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold arbiter_kitMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
