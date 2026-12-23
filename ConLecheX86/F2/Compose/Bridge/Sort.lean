import ConLecheX86.F2.Compose.Bridge.MakerW
import ConLecheX86.F2.Compose.Bridge.WkGen
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.G0

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

theorem sortWC_of_mkSortC {σ : Type} [IndCtx σ] {W : ConLecheX86.F2.Prove.F11.G0.SView}
    (L : ConLecheX86.F2.Compose.Bridge.GenLaws W)
    (hss : ∀ (s : σ) (st : Store), IndCtx.store (IndCtx.setStore s st) = st) {d : Nat} {e : Int64}
    (hm : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets d e) :
    (ConLecheX86.F2.Prove.F11.G0.sortWC σ W).Meets d e :=
  ConLecheX86.F2.Compose.Bridge.wFnC_of_genMaker (c := ConLecheX86.F2.Prove.Store.MkSort.mkSortC) L hss
    (fun s t => t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
      ((IndCtx.store s).decodeL t.regs.rdi.toBitVec.toNat).isSome)
    (fun t => .e (.sort t.regs.rdi.toBitVec.toNat)) (fun _ => [2])
    (fun s img g t => ⟨IndCtx.store s, img, g, t.regs.rdi.toBitVec.toNat⟩)
    (fun _ _ _ _ _ hh => hh)
    (fun _ _ _ _ hg _ ⟨_, hd⟩ => ⟨hg, hd, rfl⟩)
    (fun _ _ _ _ hsa hga => ⟨hsa, hga⟩)
    (fun _ _ _ _ _ _ hh => hh)
    (fun _ _ _ _ he => he.1)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ ⟨_, hd⟩ => hd) (fun _ _ hw => hw) hm

theorem sortWC_wk_of_mkSortC (T : TierI) (G : TGen T.V) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat)
    (lim : BitVec 64) (nw : Nat) {d : Nat} {e : Int64}
    (hm : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets d e) :
    (@ConLecheX86.F2.Prove.F11.G0.sortWC _ RState T.I (Wk T fe σ0 x0 φ0 lim nw)).Meets d e := by
  letI : IndCtx RState := T.I
  exact sortWC_of_mkSortC (genLaws_wk T G fe σ0 x0 φ0 lim nw) (fun s st => by rw [T.setStore_eq, T.store_eq]) hm

end ConLecheX86.F2.Compose.Bridge
