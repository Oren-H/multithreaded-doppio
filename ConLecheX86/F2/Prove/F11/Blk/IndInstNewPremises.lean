import ConLecheX86.F2.Prove.F11.Blk.IndInstPremises
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockLps

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
  ConLecheX86.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Blk.IndInstPremises
open_if_ns ConLecheX86.Prove.F11.Blk.IndInstPremises
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

theorem inst_new_premises (I : IndCtx RState) {nPd : Nat} {block : List CInfoH} {s s' : RState}
    {p : BlockShape} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {σ3 : RState}
    (hM : readBlockF2 nPd block s = .ok (.ok p, s'))
    (hsl : G2.ShapeLive σ3.store p) (henv : EnvOKW fe σ3.store img e) (hsrc : RuleCtorSrc fe p) :
    (∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, IsNameN σ3.store rl.ctor) ∧
      (∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) :=
  ⟨rule_ctor_name hsl henv hsrc, ConLecheX86.F2.Prove.F11.Blk.ReadBlockLps.readBlock_lps hM⟩

end ConLecheX86.F2.Prove.F11.Blk.IndInstPremises
