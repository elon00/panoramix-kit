import LeanVerify.Correctness
namespace LeanVerify
def panoramix_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (panoramix_kitMint panoramix_kitInit 2 (2 * panoramix_kitUnitCostWei)).isSome = true := by decide
example : panoramix_kitMint { panoramix_kitInit with locked := 2 } 1 panoramix_kitUnitCostWei = none := by decide
example : panoramix_kitAcceptOwner panoramix_kitInit 0 = none := by decide
end LeanVerify
