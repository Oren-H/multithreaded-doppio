import ConLecheX86.F2.Prove.F11.Iota.AnnIdent
import ConLecheX86Text.F2

open Kraken.X64

open X86WP.Heap hiding fld fld_lt
open X86WP X86WP.Mech X86WP.Loop X86WP.Heap.SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.Parts

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open ConLecheX86.Prove.Store (fld pack FieldsOK2 StoreImgOK2 u64At hdrAt u64At_pack unit_val)
open ConLecheX86.Prove.F7.M2c.CtorView (wpS_rd rd_fld rd_fld0 rdok_fld rdok_fld0 zx_ofNat32 ofNat_eq_lit
  ofNat_ne_lit end_any fld_lt sw_fld)

theorem code_eq_text : AnnIdentT.code = ConLecheX86.Text.F2.fn.ib_ann_ident := by rfl

section Meets

variable [XHost]

theorem ib_ann_ident_meets (T : ConLecheX86.F2.Prove.F11.TierI) (W : ConLecheX86.F2.Prove.F7.KView) (hV : T.V = ConLecheX86.F2.Prove.F11.Iota.Parts.KView.withEnvL W) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_ann_ident k) (nd n : Nat)
    (hfind : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hbvar : (ConLecheX86.F2.Prove.F11.mkBVarK T nd).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hstr : (ConLecheX86.F2.Prove.F11.internStrK T nd).Meets 0 (Kraken.Labels.label! "st_intern_str"))
    (hnstr : (ConLecheX86.F2.Prove.F11.mkNStrK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nstr")) :
    (@ConLecheX86.F2.Prove.F11.Iota.annIdentC _ T.V T.I (32 + nd) n).Meets 0 (Kraken.Labels.label! "ib_ann_ident") := by
  obtain ⟨V, K, I, hIeq, hro⟩ := T
  dsimp only at hV
  subst hV
  have hst : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, hIeq, hro⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } := ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, hIeq, hro⟩
  have heq : ∀ u v, I.isEquivL u v = isEquivLHF2 u v := ConLecheX86.F2.Prove.F11.TierI.isEquivL_eq ⟨_, K, I, hIeq, hro⟩
  exact annIdent_meets_code W I ⟨hst, heq⟩ hset (code_eq_text ▸ hk) nd n hfind hbvar hstr hnstr

end Meets

end ConLecheX86.F2.Prove.F11.Iota.Parts
