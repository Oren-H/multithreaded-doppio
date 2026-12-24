import ConLecheX86.M3c.Whnf
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.Base

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model ConLecheX86.Model.M3c

namespace ConLecheX86.F2.Prove.F11.Strict.M3c

variable {dd : Nat}

theorem st_Red_mkE (v : NodeE) : St dd (Red.mkEF2 v) := by
  unfold Red.mkEF2; exact st_runW (fun st a st' hi => DeclFlags.ctx (intern_keeps (.e v) st a st' hi))

theorem st_Red_mkEMk (v : NodeE) : St dd (Red.mkEMkF2 v) := by
  unfold Red.mkEMkF2; exact st_runW (fun st a st' hi => DeclFlags.ctx (internC2_declFlags (v := .e v) hi))

theorem st_Red_mkApp (f a : Handle) : St dd (Red.mkAppF2 f a) := by
  unfold Red.mkAppF2; exact st_Red_mkE _

theorem st_Red_mkLs (us : List Handle) : St dd (Red.mkLsF2 us) := by
  unfold Red.mkLsF2; exact st_runW (fun st a st' hi => DeclFlags.ctx (intern_keeps (.ls us) st a st' hi))

theorem st_Red_lsNil : St dd Red.lsNilF2 := by
  unfold Red.lsNilF2; exact st_Red_mkLs _

theorem st_Red_mkAppN : ∀ (f : Handle) (args : List Handle), St dd (Red.mkAppNF2 f args)
  | f, [] => st_pure _
  | f, a :: as => by
    unfold Red.mkAppNF2
    exact st_bind (st_Red_mkApp f a) (fun f' => st_Red_mkAppN f' as)

theorem st_lsNil : St dd lsNilF2 := by
  unfold lsNilF2; exact st_liftW (fun st a st' hi => DeclFlags.ctx (intern_keeps (.ls []) st a st' hi))

theorem st_mkE (v : NodeE) : St dd (mkEF2 v) := by
  unfold mkEF2; exact st_liftW (fun st a st' hi => DeclFlags.ctx (intern_keeps (.e v) st a st' hi))

theorem st_mkL (v : NodeL) : St dd (mkLF2 v) := by
  unfold mkLF2; exact st_liftW (fun st a st' hi => DeclFlags.ctx (intern_keeps (.l v) st a st' hi))

theorem st_mkAppH (f a : H) : St dd (mkAppHF2 f a) := by
  unfold mkAppHF2; exact st_mkE _

theorem st_mkConstH (n us : H) : St dd (mkConstHF2 n us) := by
  unfold mkConstHF2; exact st_mkE _

theorem st_mkNatLitH (n : Nat) : St dd (mkNatLitHF2 n) := by
  unfold mkNatLitHF2; exact st_mkE _

theorem st_mkEMk (v : NodeE) : St dd (ConLecheX86.Model.mkEMkF2 v) := by
  unfold ConLecheX86.Model.mkEMkF2
  exact st_liftW (fun st a st' hi => DeclFlags.ctx (internC2_declFlags (v := .e v) hi))

theorem st_mkNatLitHMk (n : Nat) : St dd (mkNatLitHMkF2 n) := by
  unfold mkNatLitHMkF2; exact st_mkEMk _

theorem st_mkConstWk (fe : EnvV) (w : WkN) (us : H) : St dd (mkConstWkF2 fe w us) := by
  unfold mkConstWkF2; exact st_mkConstH _ _

theorem st_levelZeroH : St dd levelZeroHF2 := by
  unfold levelZeroHF2; exact st_mkL _

theorem st_rawNatLitH (fe : EnvV) (e : H) : St dd (rawNatLitH?F2 fe e) := by
  unfold rawNatLitH?F2
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · exact st_pure _
  · refine st_bind (rd_levelsNilQH _) (fun b => ?_)
    split
    · split
      · exact st_bind (st_mkNatLitH 0) (fun _ => st_pure _)
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_constValMissH (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (c : H) :
    St dd (constValMissHF2 fe c) := by
  unfold constValMissHF2
  refine st_bind (rd_viewE c) (fun v => ?_)
  split
  · refine st_bind (rd_Red_findC fe _) (fun o => ?_)
    split
    · exact hinst _ _ _
    · exact st_throw _
  · exact st_throw _

theorem st_constValH (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (c : H) :
    St dd (constValHF2 fe c) := by
  unfold constValHF2
  exact st_constValAtFH (compute := constValMissHF2 fe) fe
    (fun k => st_constValMissH fe hinst k) c

theorem st_unfoldDefinitionH (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (e : H) :
    St dd (unfoldDefinitionHF2 fe e) := by
  unfold unfoldDefinitionHF2
  refine st_bind (rd_Red_appFn e) (fun hd => ?_)
  refine st_bind (rd_viewE hd) (fun v => ?_)
  split
  · refine st_bind (rd_Red_findC fe _) (fun o => ?_)
    split
    · refine st_bind (rd_lsLen _) (fun n => ?_)
      split
      · refine st_bind (st_constValH fe hinst hd) (fun v' => ?_)
        refine st_bind (rd_Red_appArgs e) (fun args => ?_)
        exact st_bind (st_Red_mkAppN v' args) (fun _ => st_pure _)
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_reduceByteH {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat) (e : H) :
    St depth (reduceByteHF2 K fe depth e) := by
  unfold reduceByteHF2
  repeat' (first
    | with_reducible exact st_pure _
    | with_reducible exact hK.whnf _ _
    | with_reducible exact rd_viewE _
    | with_reducible exact rd_levelsNilQH _
    | with_reducible exact rd_rawByteLitH _
    | with_reducible exact rd_rawNatIdxH _ _
    | with_reducible exact rd_Red_byteLitH _
    | with_reducible exact rd_Red_bytesOf _
    | with_reducible exact st_mkNatLitH _
    | with_reducible refine st_bind ?_ (fun _ => ?_)
    | split)

theorem st_reduceNatH {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat) (e : H) :
    St depth (reduceNatHMkF2 K fe depth e) := by
  unfold reduceNatHMkF2
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · refine st_bind (rd_viewE _) (fun v1 => ?_)
    split
    · refine st_bind (rd_levelsNilQH _) (fun b => ?_)
      split
      · exact st_pure _
      · split
        · refine st_bind (rd_natLitV fe) (fun _ => ?_)
          split
          · refine st_bind (hK.whnf depth _) (fun w => ?_)
            refine st_bind (st_rawNatLitH fe w) (fun o => ?_)
            split
            · refine st_bind (rd_maxNatSizeH) (fun m => ?_)
              split
              · exact st_failE _
              · exact st_bind (st_mkNatLitHMk _) (fun _ => st_pure _)
            · exact st_pure _
          · exact st_pure _
        · exact st_reduceByteH hK fe depth e
    · refine st_bind (rd_viewE _) (fun v2 => ?_)
      split
      · refine st_bind (rd_levelsNilQH _) (fun b => ?_)
        split
        · exact st_pure _
        · split
          · refine st_bind (hK.whnf depth _) (fun w1 => ?_)
            refine st_bind (st_rawNatLitH fe w1) (fun o1 => ?_)
            split
            · refine st_bind (hK.whnf depth _) (fun w2 => ?_)
              refine st_bind (st_rawNatLitH fe w2) (fun o2 => ?_)
              split
              · refine st_bind (rd_maxNatSizeH) (fun m => ?_)
                split
                · exact st_failE _
                · split
                  ·
                    dsimp only
                    repeat' (first
                      | exact st_pure _
                      | exact st_failE _
                      | exact st_mkNatLitH _
                      | exact st_mkNatLitHMk _
                      | (refine st_bind ?_ (fun _ => ?_))
                      | split)
                  · refine st_bind st_lsNil (fun u => ?_)
                    exact st_bind (st_mkConstWk fe _ u) (fun _ => st_pure _)
              · exact st_pure _
            · exact st_pure _
          · exact st_reduceByteH hK fe depth e
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_Red_inst1 (e v : Handle) (d : Nat) : St dd (Red.inst1F2 e v d) := by
  unfold Red.inst1F2; exact st_runW (fun _ _ _ hg => DeclFlags.ctx (inst1W_ext hg))

theorem st_Red_instRevRange (e : Handle) (vs : Array Handle) (s n d : Nat) :
    St dd (Red.instRevRangeF2 e vs s n d) := by
  unfold Red.instRevRangeF2; exact st_runW (fun _ _ _ hg => DeclFlags.ctx (instRevRangeW_decl hg))

theorem st_Red_instRev (e : Handle) (vs : Array Handle) (d : Nat) :
    St dd (Red.instRevF2 e vs d) := by
  unfold Red.instRevF2; exact st_runW (fun _ _ _ hg => DeclFlags.ctx (instRevW_decl hg))

end ConLecheX86.F2.Prove.F11.Strict.M3c
