import ConLecheX86.Prove.F11.Iota.AnnIdentK
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Iota.Parts

open ConLecheX86.Prove.F11.Iota.Parts (DefLive)

theorem DefLive_of [XHost] {fe : EnvV} {st : Store} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (h : ConLecheX86.F2.Prove.F7.EnvOKW fe st img e) : DefLive st fe :=
  fun _ _ _ _ hf => h.decs.val_live hf rfl

def KView.withEnvL [XHost] (W : ConLecheX86.F2.Prove.F7.KView) : ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.F7.KView.withEnv W

section
variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView)

/-- **The one place the proof gets `DefLive` from the view.** -/
theorem defLive_of_view {fe : EnvV} {st : Store} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (h : (KView.withEnvL W).envOK fe st img e) : DefLive st fe := DefLive_of h

theorem wpS_callEnvFindL {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 f)
    (y : ConLecheX86.F2.Prove.F7.KArgs (KView.withEnvL W) β) (x : ConLecheX86.F2.Prove.F7.KImg (KView.withEnvL W))
    (σ : RState) (φ : Nat) (xc : SepProp) (nm : Handle)
    (hmem : P ⊢ ConLecheX86.F2.Prove.F7.KAt (KView.withEnvL W) y x φ xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = nm) (hnm : ∃ v, σ.store.node? nm = some (.n v))
    (hrep : ConLecheX86.F2.Prove.F7.KRep (KView.withEnvL W) y.fe x σ) (hφ : φ < 2 ^ 64)
    (hacc : ConLecheX86.F2.Prove.F7.KAcc (KView.withEnvL W) y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (φ' : Nat), φ' ≤ φ →
      ConLecheX86.Prove.F7.FindAns y.fe σ.store x.env nm (afterCall s s') →
      (afterCall s s').regs.rdi = s.regs.rdi → (afterCall s s').regs.r9 = s.regs.r9 →
      (afterCall s s').regs.r10 = s.regs.r10 → (afterCall s s').regs.r11 = s.regs.r11 →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (ConLecheX86.F2.Prove.F7.KAt (KView.withEnvL W) y x φ' xc s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) :=
  ConLecheX86.F2.Prove.F7.wpS_callEnvFind W htgt hc y x σ φ xc nm hmem h14 h15 hrdi hnm hrep hφ hacc harea hlo8
    hal hdf hret hend

end

end ConLecheX86.F2.Prove.F11.Iota.Parts
