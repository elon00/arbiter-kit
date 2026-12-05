import LeanVerify.Transitions
namespace LeanVerify
def arbiter_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= arbiter_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
