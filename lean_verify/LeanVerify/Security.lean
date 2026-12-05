import LeanVerify.Invariants
namespace LeanVerify
theorem panoramix_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : panoramix_kitMint st amt val = none := by
  simp [panoramix_kitMint, hLock]

theorem panoramix_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * panoramix_kitUnitCostWei) : panoramix_kitMint st amt val = none := by
  unfold panoramix_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem panoramix_kit_zero_owner_rejected (st : ContractState) :
    panoramix_kitAcceptOwner st 0 = none := by
  simp [panoramix_kitAcceptOwner]
end LeanVerify
