module

public import ConLecheX86.M4a.Real
public import ConLecheX86.F2.Models.DefeqGLink
public import ConLecheX86.F2.Models.PropIrrelLink

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

def m3BodiesPI (fe : EnvV) : Bodies where
  whnfCore := fun eager k c => whnfCoreBodyH fe eager k c
  whnf := M3c.whnfBodyH fe
  infer := inferB fe
  inferIO := inferIOB fe
  defeq := M3c.defeqBodyBG (fun _ k => M3c.propIrrelSH k fe) (fun eager k => M3c.lazyDeltaStepH eager k fe) fe

end ConLecheX86.Model

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

theorem m3BodiesPI_ok : ArmsOK m3BodiesPI := fun {P env fe} henv =>
  { whnfCore := whnfCoreBodyH_spec P env fe henv
    whnf := M3c.whnfBodyH_spec henv
    infer := inferB_link henv
    inferW := fun eager k hk => BodySpecW.of_infer (inferB_link henv eager k hk)
    inferIO := inferIOB_link henv
    defeq := M3c.defeqBodyBG_spec
      (fun _ _ hk => fun hs ha hb hwa hwb => M3c.propIrrelSH_spec hk hs ha hb hwa hwb)
      (fun _ _ hk henv => M3c.lazyDeltaStepH_ok hk henv) henv }

theorem theCheckerPI_pureAccepts {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) {b pb : ByteArray}
    (h : checkWith (theChecker m3BodiesPI room cap preB) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore m3BodiesPI)} {rs : List DeclH},
      frontH (knotCore m3BodiesPI) Parse.rdScan room cap preB Prep.prepH knotInit b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b :=
  theChecker_pureAccepts m3BodiesPI_ok hcap1 hcap2 h hpins

end ConLecheX86.Link
