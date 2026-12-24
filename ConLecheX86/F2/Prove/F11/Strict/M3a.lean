import ConLecheX86.M3a.WhnfCore
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.Levels

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.F2.Prove.F11.Strict.M3c
open ConLecheX86.F2.Prove.F11.Strict.Infer

namespace ConLecheX86.F2.Prove.F11.Strict.M3a

variable {dd : Nat}

theorem st_isEquivLH (u v : Handle) : St dd (isEquivLHF2 u v) :=
  (Levels.isEquivLH_st u v)

theorem st_Red_nameH (n : ConLeche.Name) : St dd (Red.nameHF2 n) := by
  unfold Red.nameHF2
  exact st_runW (fun st h st' hr => DeclFlags.ctx (internName_decl n st h st' hr))

theorem st_Red_findName (fe : EnvV) (n : ConLeche.Name) :
    St dd (Red.findNameF2 fe n) := by
  unfold Red.findNameF2
  exact st_bind (st_Red_nameH n)
    (fun _ => rd_Red_findC fe _)

theorem st_Red_natLitH (fe : EnvV) : St dd (Red.natLitHF2 fe) := by
  unfold Red.natLitHF2
  refine st_bind (st_Red_findName fe _) (fun _ => ?_)
  refine st_bind (st_Red_findName fe _) (fun _ => ?_)
  refine st_bind (st_Red_findName fe _) (fun _ => ?_)
  exact st_pure _

theorem st_Red_strLitH (fe : EnvV) : St dd (Red.strLitH fe) :=
  rd_Red_strLitH fe

theorem st_Red_byteLitH (fe : EnvV) : St dd (Red.byteLitH fe) :=
  rd_Red_byteLitH fe

theorem st_Red_mkAppRangeF (args : Array Handle) :
    ∀ (n i j : Nat) (f : Handle), j - i ≤ n → St dd (Red.mkAppRangeF2 f args i j) := by
  intro n
  induction n with
  | zero =>
    intro i j f hn
    unfold Red.mkAppRangeF2
    split
    · rename_i h; exact absurd h.1 (by lia)
    · exact st_pure _
  | succ n ih =>
    intro i j f hn
    unfold Red.mkAppRangeF2
    split
    · rename_i h
      exact st_bind (M3c.st_Red_mkApp _ _) (fun _ => ih (i + 1) j _ (by lia))
    · exact st_pure _

theorem st_Red_mkAppRange (f : Handle) (args : Array Handle) (i j : Nat) :
    St dd (Red.mkAppRangeF2 f args i j) :=
  st_Red_mkAppRangeF args (j - i) i j f (Nat.le_refl _)

theorem st_Red_const0 (n : ConLeche.Name) : St dd (Red.const0F2 n) := by
  unfold Red.const0F2
  refine st_bind (st_Red_nameH n) (fun _ => ?_)
  exact st_bind st_Red_lsNil (fun _ => M3c.st_Red_mkE _)

theorem st_Red_constZ (n : ConLeche.Name) : St dd (Red.constZF2 n) := by
  unfold Red.constZF2
  refine st_bind (st_runW (fun st h st' hr => DeclFlags.ctx (intern_flags2 hr))) (fun _ => ?_)
  refine st_bind (st_Red_nameH n) (fun _ => ?_)
  exact st_bind (st_Red_mkLs _) (fun _ => M3c.st_Red_mkE _)

theorem st_Red_natLitToCtor (n : Nat) : St dd (Red.natLitToCtorMkF2 n) := by
  unfold Red.natLitToCtorMkF2
  split
  · exact st_Red_const0 _
  · refine st_bind (st_Red_const0 _) (fun _ => ?_)
    exact st_bind (M3c.st_Red_mkEMk _) (fun _ => M3c.st_Red_mkApp _ _)

theorem st_Red_strLitToCtor (s : String) : St dd (Red.strLitToCtorF2 s) := by
  unfold Red.strLitToCtorF2
  refine st_bind (st_Red_constZ _) (fun _ => ?_)
  refine st_bind (st_Red_const0 _) (fun _ => ?_)
  refine st_bind (st_Red_const0 _) (fun _ => ?_)
  refine st_bind (st_Red_constZ _) (fun _ => ?_)
  refine st_bind (M3c.st_Red_mkApp _ _) (fun _ => ?_)
  refine st_bind (M3c.st_Red_mkApp _ _) (fun _ => ?_)
  refine st_bind (st_foldrM ?_ _ _) (fun _ => ?_)
  · intro c e
    refine st_bind (st_Red_mkE _) (fun _ => ?_)
    refine st_bind (M3c.st_Red_mkApp _ _) (fun _ => ?_)
    exact st_bind (M3c.st_Red_mkApp _ _) (fun _ => M3c.st_Red_mkApp _ _)
  · exact st_bind (st_Red_const0 _) (fun _ => M3c.st_Red_mkApp _ _)

theorem st_Red_byteLitDataH (b : ByteArray) : St dd (Red.byteLitDataHF2 b) := by
  unfold Red.byteLitDataHF2
  refine st_bind (st_Red_constZ _) (fun _ => ?_)
  refine st_bind (st_Red_const0 _) (fun _ => ?_)
  refine st_bind (st_Red_constZ _) (fun _ => ?_)
  refine st_bind (st_Red_const0 _) (fun _ => ?_)
  refine st_bind (st_Red_constZ _) (fun _ => ?_)
  refine st_bind (M3c.st_Red_mkApp _ _) (fun _ => ?_)
  refine st_bind (M3c.st_Red_mkApp _ _) (fun _ => ?_)
  refine st_bind (M3c.st_Red_mkApp _ _) (fun _ => ?_)
  refine st_bind (st_foldrM ?_ _ _) (fun _ => M3c.st_Red_mkApp _ _)
  intro c e
  refine st_bind (st_Red_mkE _) (fun _ => ?_)
  refine st_bind (M3c.st_Red_mkApp _ _) (fun _ => ?_)
  exact st_bind (M3c.st_Red_mkApp _ _) (fun _ => M3c.st_Red_mkApp _ _)

theorem st_Red_litProjH (fe : EnvV) (sn : Handle) (i w : Nat) : St dd (Red.litProjHF2 fe sn i w) := by
  unfold Red.litProjHF2
  repeat' (first
    | with_reducible exact st_pure _
    | with_reducible exact st_throw _
    | with_reducible refine st_get_bind ?_ (fun _ => ?_)
    | exact fun _ => rfl
    | with_reducible exact st_Red_strLitH _
    | with_reducible exact st_Red_byteLitH _
    | with_reducible exact rd_Red_bytesOf _
    | with_reducible exact st_Red_byteLitDataH _
    | with_reducible exact st_Red_mkE _
    | with_reducible refine st_bind ?_ (fun _ => ?_)
    | split)

theorem st_Red_ofListTyH : St dd Red.ofListTyHF2 := by
  unfold Red.ofListTyHF2
  refine st_bind (st_Red_constZ _) (fun _ => ?_)
  refine st_bind (st_Red_const0 _) (fun _ => ?_)
  refine st_bind (M3c.st_Red_mkApp _ _) (fun _ => ?_)
  exact st_bind (st_Red_const0 _) (fun _ => M3c.st_Red_mkE _)

theorem st_Red_charOfNatTyH : St dd Red.charOfNatTyHF2 := by
  unfold Red.charOfNatTyHF2
  refine st_bind (st_Red_const0 _) (fun _ => ?_)
  exact st_bind (st_Red_const0 _) (fun _ => M3c.st_Red_mkE _)

theorem st_Red_sortOneH : St dd Red.sortOneHF2 := by
  unfold Red.sortOneHF2
  refine st_bind (st_runW (fun st h st' hr => DeclFlags.ctx (intern_flags2 hr))) (fun _ => ?_)
  refine st_bind (st_runW (fun st h st' hr => DeclFlags.ctx (intern_flags2 hr))) (fun _ => ?_)
  exact st_Red_mkE _

theorem st_Red_ofListOnH (fe : EnvV) : St dd (Red.ofListOnHF2 fe) := by
  unfold Red.ofListOnHF2
  repeat' (first
    | with_reducible exact st_pure _
    | with_reducible refine st_get_bind ?_ (fun _ => ?_)
    | exact fun _ => rfl
    | with_reducible exact st_Red_ofListTyH
    | with_reducible exact st_Red_charOfNatTyH
    | with_reducible exact st_Red_sortOneH
    | with_reducible refine st_bind ?_ (fun _ => ?_)
    | split)

theorem st_Red_strOfListExpandH (fe : EnvV) (a b : Handle) : St dd (Red.strOfListExpandHF2 fe a b) := by
  unfold Red.strOfListExpandHF2
  repeat' (first
    | with_reducible exact st_pure _
    | with_reducible exact rd_Red_view _
    | with_reducible exact rd_Red_lsLen _
    | with_reducible exact rd_Red_strOf _
    | with_reducible exact st_Red_ofListOnH _
    | with_reducible exact st_Red_strLitToCtor _
    | with_reducible refine st_bind ?_ (fun _ => ?_)
    | split)

theorem st_askRangeH (t : Handle) (args : Array Handle) (s i : Nat) : St dd (askRangeHF2 t args s i) := by
  unfold askRangeHF2
  exact st_get_bind (fun _ => rfl) (fun _ => st_asksIf (st_Red_instRevRange _ _ _ _ _))

theorem st_askBetaH (e t : Handle) (args : Array Handle) (s i : Nat) : St dd (askBetaHF2 e t args s i) := by
  unfold askBetaHF2
  exact st_get_bind (fun _ => rfl) (fun _ => st_asksIf (st_Red_instRevRange _ _ _ _ _))

theorem st_betaPeelF (e : Handle) (args : Array Handle) :
    ∀ (n i s : Nat) (t : Handle), args.size - i ≤ n → St dd (betaPeelHF2 e t s args i) := by
  intro n
  induction n with
  | zero =>
    intro i s t hn
    unfold betaPeelHF2
    split
    · rename_i hi; exact absurd hi (by lia)
    · exact st_bind (st_askBetaH _ _ _ _ _) (fun _ => st_pure _)
  | succ n ih =>
    intro i s t hn
    unfold betaPeelHF2
    split
    · rename_i hi
      refine st_bind (rd_Red_view t) (fun v => ?_)
      split
      · exact ih (i + 1) s _ (by lia)
      · refine st_bind (st_askBetaH _ _ _ _ _) (fun _ => ?_)
        exact st_bind (st_Red_mkAppRange _ _ _ _) (fun _ => st_pure _)
    · exact st_bind (st_askBetaH _ _ _ _ _) (fun _ => st_pure _)

theorem st_betaPeelH (e t : Handle) (s : Nat) (args : Array Handle) (i : Nat) :
    St dd (betaPeelHF2 e t s args i) :=
  st_betaPeelF e args (args.size - i) i s t (Nat.le_refl _)

theorem st_reduceProjCoreH (fe : EnvV) (sn : Handle) (i : Nat) (c : Handle) :
    St dd (reduceProjCoreHF2 fe sn i c) := by
  unfold reduceProjCoreHF2
  refine st_bind (rd_Red_view c) (fun v => ?_)
  split
  · exact st_Red_litProjH _ _ _ _
  · refine st_bind (rd_Red_findProj fe sn i) (fun en => ?_)
    split
    · refine st_bind (rd_Red_appFn c) (fun hd => ?_)
      refine st_bind (rd_Red_view hd) (fun hv => ?_)
      split
      · refine st_bind (rd_Red_appArgs c) (fun as => ?_)
        refine st_bind (rd_Red_lsLen _) (fun nus => ?_)
        split
        · split
          · refine st_bind (st_pure _) (fun _ => ?_)
            refine st_bind (st_projCertH fe _ as) (fun _ => ?_)
            split
            · exact st_pure _
            · exact st_pure _
          · refine st_bind (st_Red_mkE _) (fun _ => ?_)
            refine st_bind (st_projCertH fe _ as) (fun _ => ?_)
            split
            · exact st_pure _
            · exact st_pure _
        · exact st_pure _
      · exact st_pure _
    · exact st_pure _

end ConLecheX86.F2.Prove.F11.Strict.M3a
