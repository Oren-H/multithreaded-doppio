import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.Infer.Text
import ConLecheX86.Hand.Prove.F7.InferNio

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

variable [XHost]

theorem _root_.ConLecheX86.Hand.Prove.F7.InferNio.nio_meets_today {k : Nat} (hi : XInfixAt ConLecheX86.Text.Version37.fn.infer k) (W : KView) (L : Lim2)
    (mkB : EnvV → Bodies)
    (hB : ∀ fe, (mkB fe).infer = ConLecheX86.F2.Prove.Head.inferB L fe ∧ (mkB fe).inferIO = inferIOBF2 fe)
    (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle))
    (putX : EnvV → Bool → Nat → Handle → Handle → RM Unit)
    (hpx : ∀ fe e, probeX fe e 1 = probeU fe e .inferIO) (hux : ∀ fe e, putX fe e 1 = ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L fe e .inferIO)
    {ngt npt ngx npx : Nat} (hngt : ngt + 512 ≤ cStackSlack) (hnpt : npt + 512 ≤ cStackSlack)
    (hngx : ngx + 512 ≤ cStackSlack) (hnpx : npx + 512 ≤ cStackSlack)
    (htg : (typeGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) (fun fe e => probeU fe e .infer) ngt).Meets 0
      (Kraken.Labels.label! "kr_type_get"))
    (hT1 : T1Inline (ConLecheX86.F2.Prove.F7.KView.withEnv W) (fun fe e => probeU fe e .infer))
    (htp : (typePutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L fe e .infer) npt).Meets 0
      (Kraken.Labels.label! "kr_type_put"))
    (hPI : T1PutInline (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L fe e .infer))
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hxg : (xGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeX ngx).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hxp : (xPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putX npx).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hbody : ∀ f, 1 ≤ f → KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) (ConLecheX86.F2.Prove.F7.theKnot L mkB) (f + 1) →
      (bodyC L W (ConLecheX86.F2.Prove.F7.theKnot L mkB) f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (n : Nat) (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) (ConLecheX86.F2.Prove.F7.theKnot L mkB) n) :
    (inferNioC (ConLecheX86.F2.Prove.F7.KView.withEnv W) (ConLecheX86.F2.Prove.F7.theKnot L mkB) n).Meets 0
      (Kraken.Labels.label! "infer_nio") :=
  ConLecheX86.Hand.Prove.F7.InferNio.nio_meets_code (ConLecheX86.F2.Prove.F7.theKnot L mkB) (ConLecheX86.F2.Prove.F7.Infer.Text.hk_entry hi)
    (ConLecheX86.F2.Prove.F7.Infer.Text.hk_nio hi) W (fun fe e => probeU fe e .infer)
    (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L fe e .infer) probeX putX
    (fun fe f e d i => ConLecheX86.F2.Prove.F7.Infer.Entry.today_slotI L mkB hB fe f e d i)
    (fun fe f e d i => by rw [hpx, hux]; exact ConLecheX86.F2.Prove.F7.Infer.Entry.today_slotIO L mkB hB fe f e d i)
    hngt hnpt hngx hnpx htg hT1 htp hPI hfar hxg hxp hbody n hbelow

end ConLecheX86.F2.Prove.F7.Infer.Entry
