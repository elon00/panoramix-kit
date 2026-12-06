import LeanVerify.Transitions
namespace LeanVerify
def panoramix_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= panoramix_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
