module

public import ConLecheX86.F2.Models.AliasMk
public import ConLecheX86.F2.Models.AliasSites
public import ConLecheX86.M5.Grows
public import ConLecheX86.M5.LinkEntries

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Model.Parse

open ConLeche.Frontend

/-- `exprNode` with the four maker calls through the alias. -/
def exprNodeMk (p : PState) : ExprRec → Except Exit (Handle × Store)
  | .bvar k => liftO (p.st.mkBVar k)
  | .sort u => do liftO (p.st.mkSort (← lk p.levels u))
  | .const n us => do
    let hn ← lk p.names n
    let hus ← us.mapM (lk p.levels)
    let (hl, st₁) ← liftO (p.st.internLsMk hus)
    liftO (st₁.mkConst hn hl)
  | .app f a => do liftO (p.st.mkApp (← lk p.exprs f) (← lk p.exprs a))
  | .lam _ _ ty bd => do liftO (p.st.mkLam (← lk p.exprs ty) (← lk p.exprs bd))
  | .forallE _ _ ty bd => do liftO (p.st.mkForallE (← lk p.exprs ty) (← lk p.exprs bd))
  | .letE _ ty vl bd _ => do
    liftO (p.st.mkLetE (← lk p.exprs ty) (← lk p.exprs vl) (← lk p.exprs bd))
  | .proj tn ix s => do liftO (p.st.mkProj (← lk p.names tn) ix (← lk p.exprs s))
  | .natVal n => liftO (p.st.mkNatLitMk n)
  | .strVal s => do
    let (hs, st₁) ← liftO (p.st.internSMk s)
    liftO (st₁.mkStrLit hs)
  | .byteArrayVal b => do
    let (hb, st₁) ← liftO (p.st.internBMk b)
    liftO (st₁.mkByteLit hb)

end ConLecheX86.Model.Parse

namespace ConLecheX86.Link.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse

namespace Entries

open ConLecheX86.Model.Store

/-- `exprNode_spec` at the alias. -/
theorem exprNodeMk_spec {p : PState} {s : StateD} (hr : Rel p s) {r : ExprRec} {h : Handle}
    {st₁ : Store} (he : exprNodeMk p r = .ok (h, st₁)) :
    ∃ e, exprOf s.lk r = .ok e ∧ st₁.WF ∧ p.st ≤ st₁ ∧ st₁.decodeE h = some e := by
  cases r with
  | bvar k =>
    simp only [exprNodeMk, liftO_eq_ok] at he
    obtain ⟨w1, x1, d1⟩ := mkBVar_spec hr.wf he
    exact ⟨_, by simp only [exprOf, exprOfF, Expr.mkBvar_eq, epure], w1, x1, d1⟩
  | sort u =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hu, hu', h1⟩ := he
    obtain ⟨lu, gu, du⟩ := tbl_lookup hr.levels hr.levelsDec hu'
    obtain ⟨w1, x1, d1⟩ := mkSort_spec hr.wf du h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.level_eq_ok.2 gu, epure, eok_bind,
      Expr.mkSort], w1, x1, d1⟩
  | const n us =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hn, hn', hus, hus', ⟨hl, st₁'⟩, h1, h2⟩ := he
    obtain ⟨nn, gn, dn⟩ := tbl_lookup hr.names hr.namesDec hn'
    obtain ⟨lus, flus, dlus⟩ := mapM_lk hr.levels hr.levelsDec
      (fun i x hx => StateD.level_eq_ok.2 hx) hus'
    obtain ⟨w1, x1, d1⟩ := internLsMk_spec hr.wf (by rw [decodeLList_eq]; exact dlus) h1
    obtain ⟨w2, x2, d2⟩ := mkConst_spec w1 (decodeN_ext x1 dn) d1 h2
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.name_eq_ok.2 gn, flus, epure,
      eok_bind, Expr.mkConst], w2, x1.trans x2, d2⟩
  | app f a =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    obtain ⟨ef, gf, df⟩ := tbl_lookup hr.exprs hr.exprsDec hf'
    obtain ⟨ea, ga, da⟩ := tbl_lookup hr.exprs hr.exprsDec ha'
    obtain ⟨w1, x1, d1⟩ := mkApp_spec hr.wf df da h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.expr_eq_ok.2 gf,
      StateD.expr_eq_ok.2 ga, epure, eok_bind, Expr.mkApp], w1, x1, d1⟩
  | lam nm bi ty bd =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    obtain ⟨ef, gf, df⟩ := tbl_lookup hr.exprs hr.exprsDec hf'
    obtain ⟨ea, ga, da⟩ := tbl_lookup hr.exprs hr.exprsDec ha'
    obtain ⟨w1, x1, d1⟩ := mkLam_spec hr.wf df da h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.expr_eq_ok.2 gf,
      StateD.expr_eq_ok.2 ga, epure, eok_bind, Expr.mkLam], w1, x1, d1⟩
  | forallE nm bi ty bd =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    obtain ⟨ef, gf, df⟩ := tbl_lookup hr.exprs hr.exprsDec hf'
    obtain ⟨ea, ga, da⟩ := tbl_lookup hr.exprs hr.exprsDec ha'
    obtain ⟨w1, x1, d1⟩ := mkForallE_spec hr.wf df da h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.expr_eq_ok.2 gf,
      StateD.expr_eq_ok.2 ga, epure, eok_bind, Expr.mkForallE], w1, x1, d1⟩
  | letE nm ty vl bd nd =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨ht, ht', hv, hv', hb, hb', h1⟩ := he
    obtain ⟨et, gt, dt⟩ := tbl_lookup hr.exprs hr.exprsDec ht'
    obtain ⟨ev, gv, dv⟩ := tbl_lookup hr.exprs hr.exprsDec hv'
    obtain ⟨eb, gb, db⟩ := tbl_lookup hr.exprs hr.exprsDec hb'
    obtain ⟨w1, x1, d1⟩ := mkLetE_spec hr.wf dt dv db h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.expr_eq_ok.2 gt,
      StateD.expr_eq_ok.2 gv, StateD.expr_eq_ok.2 gb, epure, eok_bind, Expr.mkLetE], w1, x1, d1⟩
  | proj tn ix sx =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hn, hn', hs, hs', h1⟩ := he
    obtain ⟨nn, gn, dn⟩ := tbl_lookup hr.names hr.namesDec hn'
    obtain ⟨es, gs, ds⟩ := tbl_lookup hr.exprs hr.exprsDec hs'
    obtain ⟨w1, x1, d1⟩ := mkProj_spec hr.wf dn ds h1
    exact ⟨_, by simp only [exprOf, exprOfF, StateD.lk, StateD.name_eq_ok.2 gn,
      StateD.expr_eq_ok.2 gs, epure, eok_bind, Expr.mkProj], w1, x1, d1⟩
  | natVal n =>
    simp only [exprNodeMk, liftO_eq_ok] at he
    obtain ⟨w1, x1, d1⟩ := mkNatLitMk_spec hr.wf he
    exact ⟨_, by simp only [exprOf, exprOfF, epure, Expr.mkLit], w1, x1, d1⟩
  | strVal x =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨hs, st₁'⟩, h1, h2⟩ := he
    obtain ⟨w1, x1, d1⟩ := internSMk_spec hr.wf h1
    obtain ⟨w2, x2, d2⟩ := mkStrLit_spec w1 d1 h2
    exact ⟨_, by simp only [exprOf, exprOfF, epure, Expr.mkLit], w2, x1.trans x2, d2⟩
  | byteArrayVal b =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨hb, st₁'⟩, h1, h2⟩ := he
    obtain ⟨w1, x1, d1⟩ := internBMk_spec hr.wf h1
    obtain ⟨w2, x2, d2⟩ := mkByteLit_spec w1 d1 h2
    exact ⟨_, by simp only [exprOf, exprOfF, epure, Expr.mkLit], w2, x1.trans x2, d2⟩

end Entries

end ConLecheX86.Link.Parse

namespace ConLecheX86.Link.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Store
open ConLecheX86.Link.Kept

namespace Grow

open Entries

/-- `exprNode_grows` at the alias. -/
theorem exprNodeMk_grows {p : PState} {r : ExprRec} {h : Handle} {st₁ : Store} (hp : Inv p)
    (he : exprNodeMk p r = .ok (h, st₁)) : st₁.WF ∧ Grows p.st st₁ ∧ (st₁.decodeE h).isSome := by
  cases r with
  | bvar k =>
    simp only [exprNodeMk, liftO_eq_ok] at he
    exact intern_step (v := .e (.bvar k)) hp.wf trivial he
  | sort u =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hu, hu', h1⟩ := he
    have hk : p.st.KidsOK (.e (.sort hu)) := dec_of_get hp.levels hu'
    exact intern_step hp.wf hk h1
  | const n us =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hn, hn', hus, hus', ⟨hl, st₁'⟩, h1, h2⟩ := he
    have hk1 : p.st.KidsOK (.ls hus) := fun u hu => hp.levels u (mapM_lk_mem hus' u hu)
    obtain ⟨w1, g1, d1⟩ := internMk_step hp.wf hk1 h1
    have hk2 : st₁'.KidsOK (.e (.const hn hl)) :=
      ⟨isSome_mono (d₁ := p.st.decodeN) (d₂ := st₁'.decodeN) (fun _ _ => decodeN_ext g1.ext)
        (dec_of_get hp.names hn'), d1⟩
    obtain ⟨w2, g2, d2⟩ := intern_step w1 hk2 h2
    exact ⟨w2, g1.trans g2, d2⟩
  | app f a =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    have hk : p.st.KidsOK (.e (.app hf ha)) := ⟨dec_of_get hp.exprs hf', dec_of_get hp.exprs ha'⟩
    exact intern_step hp.wf hk h1
  | lam nm bi ty bd =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    have hk : p.st.KidsOK (.e (.lam hf ha)) := ⟨dec_of_get hp.exprs hf', dec_of_get hp.exprs ha'⟩
    exact intern_step hp.wf hk h1
  | forallE nm bi ty bd =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hf, hf', ha, ha', h1⟩ := he
    have hk : p.st.KidsOK (.e (.forallE hf ha)) :=
      ⟨dec_of_get hp.exprs hf', dec_of_get hp.exprs ha'⟩
    exact intern_step hp.wf hk h1
  | letE nm ty vl bd nd =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨ht, ht', hv, hv', hb, hb', h1⟩ := he
    have hk : p.st.KidsOK (.e (.letE ht hv hb)) :=
      ⟨dec_of_get hp.exprs ht', dec_of_get hp.exprs hv', dec_of_get hp.exprs hb'⟩
    exact intern_step hp.wf hk h1
  | proj tn ix sx =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok, lk_eq_ok] at he
    obtain ⟨hn, hn', hs, hs', h1⟩ := he
    have hk : p.st.KidsOK (.e (.proj hn ix hs)) :=
      ⟨dec_of_get hp.names hn', dec_of_get hp.exprs hs'⟩
    exact intern_step hp.wf hk h1
  | natVal n =>
    simp only [exprNodeMk, liftO_eq_ok] at he
    exact internMk_step (v := .e (.natLit n)) hp.wf trivial he
  | strVal x =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨hs, st₁'⟩, h1, h2⟩ := he
    obtain ⟨w1, g1, -⟩ := internMk_step (v := .s x) hp.wf trivial h1
    obtain ⟨-, -, d1⟩ := internSMk_spec hp.wf h1
    have hk : st₁'.KidsOK (.e (.strLit hs)) := kidsOK_strLit w1 d1
    obtain ⟨w2, g2, d2⟩ := intern_step w1 hk h2
    exact ⟨w2, g1.trans g2, d2⟩
  | byteArrayVal b =>
    simp only [exprNodeMk, ebind_eq_ok, liftO_eq_ok] at he
    obtain ⟨⟨hb, st₁'⟩, h1, h2⟩ := he
    obtain ⟨w1, g1, -⟩ := internMk_step hp.wf (kidsOK_bytes _ b) h1
    obtain ⟨-, -, d1⟩ := internBMk_spec hp.wf h1
    obtain ⟨w2, g2, d2⟩ := intern_step w1 (kidsOK_byteLit d1) h2
    exact ⟨w2, g1.trans g2, d2⟩

end Grow

end ConLecheX86.Link.Parse
