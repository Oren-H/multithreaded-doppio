import ConLecheX86.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Prove.F11.G4.Part144.MtRO
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.F7.Whnf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.LoopB

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.Mt ConLecheX86.Prove.F11.G4.Part144.MinorTy

section Model

variable {σ : Type} [IndCtx σ]

/-- A bind on a failed step of the model is that failure (the `Except` of `AM`). -/
theorem lb_bind_error {α β : Type} {ε : Type} (e : ε) (k : α → Except ε β) :
    ((Except.error e : Except ε α) >>= k) = Except.error e := rfl

/-- The callee's model of `ib_gen_binders` run, as `IDone.step`'s `hbs`. -/
theorem lb_mapM_binder (g : ClassGen) (xs : List Handle) (s0 s1 : σ) (bs : List Handle)
    (h : (@List.mapM (AM σ) _ Handle Handle (@classBinder σ _) xs).run s0 = .ok (bs, s1)) :
    (xs.mapM g.binder).run s0 = .ok (bs, s1) := h

end Model

variable [XHost] (T : TierI)

/-- A u32 list the function made in the room holds no read-only cell. -/
theorem lb_hsOut_noRO (L : BitVec 64) (hs : List Handle) : SepProp.NoRO (P1.HsOut L hs) :=
  SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj (words32_noRO _ _)

/-- `ib_gen_binders`' `out` holds no read-only cell (what the lending rule asks of the part the caller keeps). -/
theorem lb_bindSig_out_noRO : ∀ (x : P1.BindA) (v : List Handle) (st : MachineData) (rt rt' : BitVec 64),
    SepProp.NoRO (P1.bindSig.out x v st rt rt') := fun _ _ _ _ _ =>
  (SepProp.NoRO.pure _).sepConj ((lb_hsOut_noRO _ _).sepConj (SepProp.NoRO.memRegion _ _))

omit [XHost] in
/-- The DEFAULT `out` of an `ISig` (the room's junk, which is `ib_close_tele`'s) holds no read-only cell. -/
theorem lb_memRegion_out_noRO {α β : Type} : ∀ (_ : α) (_ : β) (_ : MachineData) (rt rt' : BitVec 64),
    SepProp.NoRO (memRegion rt (rt'.toNat - rt.toNat)) := fun _ _ _ _ _ =>
  SepProp.NoRO.memRegion _ _

end ConLecheX86.Prove.F11.G4.Part144.LoopB
