import ConLecheX86.Prove.F11.DgenDeclKeepC
import ConLecheX86.Prove.F11.Drv.ClassesCtorsDeclKeep
import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeepClose
import ConLecheX86.Prove.F11.Drv.ClassRecTysDeclKeepClose
import ConLecheX86.Prove.F11.Drv.ClassGenRuleDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepGRCClose

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA

variable (T : TierI)

theorem dk_genRecCheck_closed (hT : KeepsFlags T)
    (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nestedBit : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) :
    DK (@genRecCheck RState T.I mode fe p nestedBit params tbl rd ms block) :=
  ConLecheX86.Prove.F11.DgenDeclKeepC.dk_genRecCheck T hT
    (ConLecheX86.Prove.F11.Drv.DeclKeepCC.dk_classesCtors T hT)
    (ConLecheX86.Prove.F11.Drv.DeclKeepPBClose.dk_prefixBinders_closed T)
    (ConLecheX86.Prove.F11.Drv.DeclKeepCRTClose.dk_classRecTysOk' T hT)
    (fun _mode _feR _pushed _g _recCls _cvGs _cvs _cs _σ _v _σ' h =>
      ConLecheX86.Prove.F11.Drv.ClassGenRuleDeclKeep.class_recs_rules_decl_final T hT h)
    mode fe p nestedBit params tbl rd ms block

theorem gen_rec_check_decl_closed (hT : KeepsFlags T)
    {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {nestedBit : Bool}
    {params : List Handle} {tbl : List NestCtorNf} {rd : ClassRead} {ms : List TargetMajor}
    {block : List CInfoH} {σ σ' : RState} {v : EnvV × List (CValH × TargetMajor × List Handle)}
    (h : @genRecCheck RState T.I mode fe p nestedBit params tbl rd ms block σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  dk_genRecCheck_closed T hT mode fe p nestedBit params tbl rd ms block σ v σ' h

end ConLecheX86.Prove.F11.Drv.DeclKeepGRCClose
