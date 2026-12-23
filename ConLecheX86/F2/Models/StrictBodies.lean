module

public import ConLecheX86.F2.Models.StrictLink
public import ConLecheX86.M4a.Real

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

def m3BodiesS (fe : EnvV) : Bodies := { m3Bodies fe with infer := inferSB fe }

end ConLecheX86.Model

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

/-- The `infer` field of `BodiesOK` at the strict bodies is `inferSB_link`, at its own type. -/
theorem inferSB_ok_field {P env : Env} {fe : EnvV} (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k →
    BodySpec P env fe ((m3BodiesS fe).infer eager k) (inferTypeCore .verified eager env) :=
  inferSB_link henv

theorem m3BodiesS_ok : ArmsOK m3BodiesS := fun {P env fe} henv =>
  { whnfCore := whnfCoreBodyH_spec P env fe henv
    whnf := M3c.whnfBodyH_spec henv
    infer := inferSB_link henv
    inferW := fun eager k hk => BodySpecW.of_infer (inferB_link henv eager k hk)
    inferIO := inferIOB_link henv
    defeq := M3c.defeqBodyB_spec henv }

theorem theCheckerM3S_pureAccepts {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) {b pb : ByteArray}
    (h : checkWith (theChecker m3BodiesS room cap preB) b pb = .accept)
    (hpins : ∀ {σ₀ : DS (knotCore m3BodiesS)} {rs : List DeclH},
      frontH (knotCore m3BodiesS) Parse.rdScan room cap preB Prep.prepH knotInit b pb = .ok (σ₀, rs) →
        PinsNoStr σ₀.pins) :
    ConLecheX86.Check.PureAccepts b :=
  theChecker_pureAccepts m3BodiesS_ok hcap1 hcap2 h hpins

end ConLecheX86.Link
