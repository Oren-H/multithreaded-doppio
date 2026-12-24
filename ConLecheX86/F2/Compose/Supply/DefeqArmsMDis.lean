import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.DefeqArmsM
import ConLecheX86.F2.Prove.F7.BindersText
import ConLecheX86.F2.Prove.F7.DefeqStuckFinal
import ConLecheX86.F2.Prove.F7.ReduceNatTop
import ConLecheX86.F2.Prove.F7.CtxK

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.View (WholeLaws)

namespace ConLecheX86.F2.Compose.Supply.DefeqArmsMDis

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Compose (Views F7Shared DefeqArmsAt)
open ConLecheX86.F2.Compose.Bridge.KnotArmsM (KV)

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

theorem defeqArmsOut_of_below_fieldsM_dis
    (M : LMap)
    {L2 : Lim2}
    (L : WholeLaws L2)
    {code ro : Program}
    (f_si : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.Version37.fn.stuck_irrel k →
      KnotBelow (KV M L) K (n + 1) →
      (armC (KV M L) K ConLecheX86.Model.M3c.stuckIrrelHF2 n).Meets 0
        (Kraken.Labels.label! "stuck_irrel"))
    (f_ec : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.Version37.fn.eta_cert k → KnotMeets (KV M L) K n →
      (etaCertC (KV M L) K n).Meets 0 (Kraken.Labels.label! "eta_cert"))
    (f_lv : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv k →
      ∀ m : Nat, (lvlEquivC (KV M L) m).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (f_ll : ∀ [ConLecheX86.Compose.HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k →
      ∀ m : Nat, (F2.Prove.Lvl.Equiv.equivListK (KV M L) m).Meets 0
        (Kraken.Labels.label! "lvl_equiv_list"))
    [ConLecheX86.Compose.HostOf code ro]
    {kq kl kp kb kst ks klp ko kds ksi kec kle klv klo kdl kr ku : Nat}
    (hkq : XInfixAt ConLecheX86.Text.Version37.fn.quick_defeq kq)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.lazy_delta kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.defeq_proj_pair kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.defeq_binders kb)
    (hkst : XInfixAt ConLecheX86.Text.Version37.fn.lazy_delta_step kst)
    (hks : XInfixAt ConLecheX86.Text.Version37.fn.defeq_spine ks)
    (hklp : XInfixAt ConLecheX86.Text.F2.fn.lazy_delta_proj klp)
    (hko : XInfixAt ConLecheX86.Text.Version37.fn.defeq_offset ko)
    (hkdl : XInfixAt ConLecheX86.Text.Version37.fn.defeq_list kdl)
    (hkds : XInfixAt ConLecheX86.Text.Version37.fn.defeq_stuck kds)
    (hksi : XInfixAt ConLecheX86.Text.Version37.fn.stuck_irrel ksi)
    (hkec : XInfixAt ConLecheX86.Text.Version37.fn.eta_cert kec)
    (hkle : XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list kle)
    (hklv : XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv klv)
    (hklo : XInfixAt ConLecheX86.Text.Version37.fn.lit_ok klo)
    (hkr : XInfixAt ConLecheX86.Text.Version37.fn.reduce_nat kr)
    (_hku : XInfixAt ConLecheX86.Text.Version37.fn.unfold_def ku)
    (oB : (F2.Prove.F7.instRevRangeCK (KV M L) Binders.calleeNeed).Meets 0
        (Kraken.Labels.label! "inst_rev_range_c") ∧
      (ConLecheX86.F2.Prove.F7.ctxOpenC (KV M L) Binders.calleeNeed).Meets 0 (Kraken.Labels.label! "ctx_open") ∧
      ConLecheX86.F2.Prove.F7.CtxFree (KV M L))
    (oO : ConLecheX86.F2.Prove.F7.Arm.HSlots (KV M L) ∧
      ∃ nd : Nat, nd + 32 ≤ cStackSlack ∧
        (Offset.natPredC (KV M L) nd).Meets 0 (Kraken.Labels.label! "nat_pred"))
    (oS : (F2.Prove.Lvl.Equiv.equivListK (KV M L) fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (oR : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (KV M L) ∧
      ∃ nd : Nat, nd ≤ 65536 ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK (KV M L) nd).Meets 0 (Kraken.Labels.label! "lit_ok") ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.succK (KV M L) nd).Meets 0 (Kraken.Labels.label! "nat_succ") ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (KV M L) nd).Meets 0 (Kraken.Labels.label! "nat_binop") ∧
        (mkNatLitK (KV M L) nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (_oU : ∃ nd : Nat, nd ≤ 65536 ∧
      (F2.Prove.F5c.constValAtK (KV M L)).Meets 0 (Kraken.Labels.label! "const_val_at") ∧
        (ConLecheX86.F2.Prove.F7.UnfoldDef.mkAppNK (KV M L) nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (sh : F7Shared)
    (hfd : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (n : Nat)
    (hKB : KnotBelow (KV M L) K (n + 1))
    (hrp : (ConLecheX86.F2.Prove.F7.rpC (KV M L) K n).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (hsx : (ConLecheX86.F2.Prove.F7.strExpK (KV M L) 65536).Meets 0 (Kraken.Labels.label! "str_of_list_expand"))
    (hfield : (ConLecheX86.F2.Prove.F7.ProjField.fieldC (KV M L) K n).Meets 0 (Kraken.Labels.label! "proj_field"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hlast : (ConLecheX86.F2.Prove.F7.DqLast.lastC (KV M L) K n).Meets 0 (Kraken.Labels.label! "dq_last"))
    (huwl : (ConLecheX86.F2.Prove.F7.Loop.uwlC (KV M L) K UW n 4096).Meets 0
      (Kraken.Labels.label! "unfold_whnf_c"))
    (hrb : (ConLecheX86.F2.Prove.F7.reduceByteC (KV M L) K n).Meets 0 (Kraken.Labels.label! "reduce_byte")) :
    DefeqArmsAt K UW M L n :=
  ConLecheX86.F2.Compose.Supply.DefeqArmsM.defeqArmsOut_of_below_fieldsM K UW
    (M := M)
    (L2 := L2)
    (L := L)
    (code := code)
    (ro := ro)
    (f_si := f_si)
    (f_ec := f_ec)
    (f_lv := f_lv)
    (f_ll := f_ll)
    (kq := kq)
    (kl := kl)
    (kp := kp)
    (kb := kb)
    (kst := kst)
    (ks := ks)
    (klp := klp)
    (ko := ko)
    (kds := kds)
    (ksi := ksi)
    (kec := kec)
    (kle := kle)
    (klv := klv)
    (klo := klo)
    (kdl := kdl)
    (kr := kr)
    (ku := ku)
    (hkq := hkq)
    (hkl := hkl)
    (hkp := hkp)
    (hkb := hkb)
    (hkst := hkst)
    (hks := hks)
    (hklp := hklp)
    (hko := hko)
    (hkdl := hkdl)
    (hkds := hkds)
    (hksi := hksi)
    (hkec := hkec)
    (hkle := hkle)
    (hklv := hklv)
    (hklo := hklo)
    (hkr := hkr)
    (_hku := _hku)
    (oB := oB)
    (oO := oO)
    (oS := oS)
    (oR := oR)
    (_oU := _oU)
    (sh := sh)
    (hfd := hfd)
    (n := n)
    (hKB := hKB)
    (hrp := hrp)
    (hsx := hsx)
    (hfield := hfield)
    (hrefl := hrefl)
    (hlast := hlast)
    (huwl := huwl)
    (hrb := hrb)
    (defeq_binders_meets := (fun V K => ConLecheX86.F2.Prove.F7.Binders.defeq_binders_meets V K))
    (defeq_stuck_meets_final := (fun V K => ConLecheX86.F2.Prove.F7.DefeqStuck.defeq_stuck_meets_final V K))
    (reduce_nat_meets := (fun V K => ConLecheX86.F2.Prove.F7.ReduceNat.reduce_nat_meets V K))

end ConLecheX86.F2.Compose.Supply.DefeqArmsMDis

/-! Axiom prints, guarded. -/
