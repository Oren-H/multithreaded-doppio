module

public import ConLecheX86.F2.Models.AliasMk
public import ConLecheX86.F2.Models.AliasSites
public import ConLecheX86.M1.LinkEncode
public import ConLecheX86.M6.PinsLink
public import ConLecheX86.M6.PinsGrows
public import ConLecheX86.M6.BiRunLink
public import ConLecheX86.M4a.NatPinsLink
import all ConLecheX86.M1.LinkEncode
import all ConLecheX86.M6.PinsLink
import all ConLecheX86.M6.PinsGrows
import all ConLecheX86.M6.BiRunLink

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Model.Store

/-- Intern a string. -/
def encodeSMk (st : Store) (x : String) : Option (Handle × Store) := st.internSMk x

/-- Intern a name, prefix first. -/
def encodeNMk (st : Store) : Name → Option (Handle × Store)
  | .anonymous => st.mkNAnon
  | .str p x => do
    let (hp, st) ← encodeNMk st p
    let (hx, st) ← st.encodeSMk x
    st.mkNStr hp hx
  | .num p k => do
    let (hp, st) ← encodeNMk st p
    st.mkNNum hp k

end ConLecheX86.Model.Store

namespace ConLecheX86.Model.Pins

/-- **One entry interned** (the model of the written entry step): the references read, then M1's `mk*`
(a name or string entry first interns its STRING node; a constant entry first its LEVEL LIST node). -/
def entHMk (anonH lzH : Handle) (tab : Array HVal) : PEnt → SB HVal
  | .ns p s => do
    let hp ← need (getNH anonH tab p); let hs ← lift (·.internSMk s); pure (.n (← lift (·.mkNStr hp hs)))
  | .nn p i => do let hp ← need (getNH anonH tab p); pure (.n (← lift (·.mkNNum hp i)))
  | .ls u => do let hu ← need (getLH lzH tab u); pure (.l (← lift (·.mkLSucc hu)))
  | .lM u v => do
    let hu ← need (getLH lzH tab u); let hv ← need (getLH lzH tab v); pure (.l (← lift (·.mkLMax hu hv)))
  | .lI u v => do
    let hu ← need (getLH lzH tab u); let hv ← need (getLH lzH tab v); pure (.l (← lift (·.mkLIMax hu hv)))
  | .lp n => do let hn ← need (getNH anonH tab n); pure (.l (← lift (·.mkLParam hn)))
  | .b i => do pure (.e (← lift (·.mkBVar i)))
  | .f i ty => do let ht ← need (getEH tab ty); pure (.e (← lift (·.mkFVar i ht)))
  | .s u => do let hu ← need (getLH lzH tab u); pure (.e (← lift (·.mkSort hu)))
  | .c n us => do
    let hn ← need (getNH anonH tab n); let hus ← need (us.mapM (getLH lzH tab))
    let hl ← lift (·.internLsMk hus); pure (.e (← lift (·.mkConst hn hl)))
  | .a f x => do
    let hf ← need (getEH tab f); let hx ← need (getEH tab x); pure (.e (← lift (·.mkApp hf hx)))
  | .lam ty b => do
    let ht ← need (getEH tab ty); let hb ← need (getEH tab b); pure (.e (← lift (·.mkLam ht hb)))
  | .fa ty b => do
    let ht ← need (getEH tab ty); let hb ← need (getEH tab b); pure (.e (← lift (·.mkForallE ht hb)))
  | .le ty v b => do
    let ht ← need (getEH tab ty); let hv ← need (getEH tab v); let hb ← need (getEH tab b)
    pure (.e (← lift (·.mkLetE ht hv hb)))
  | .ln v => do pure (.e (← lift (·.mkNatLit v)))
  | .lstr s => do let hs ← lift (·.internSMk s); pure (.e (← lift (·.mkStrLit hs)))
  | .p sn i e => do
    let hs ← need (getNH anonH tab sn); let he ← need (getEH tab e); pure (.e (← lift (·.mkProj hs i he)))

/-- A type pin's name interned (prefix first, as M1's `encodeN`). -/
def nameHMk (n : Name) : SB Handle := lift (·.encodeNMk n)

def opHMk (anonH lzH : Handle) (o : POp) : SB OpH := do
  let _ ← need (if o.proofs.length ≤ maxProofs ∧ o.typePins.length ≤ maxTypePins then some () else none)
  let pin ← blobH anonH lzH o.pin
  let proofs ← o.proofs.mapM (blobH anonH lzH)
  let tps ← o.typePins.mapM fun (s, bl) => do
    let n ← need (nameOfStr s)
    let hn ← nameHMk n
    let hb ← blobH anonH lzH bl
    pure (hn, hb)
  pure ⟨o.op, pin, proofs, tps⟩

/-- **One variant interned** (the model of the written variant parse after the scan), IN THE FILE'S ORDER:
the toolchain string, then every operation object of the dump in turn (`opH`); then the fields picked in
`opOrder`, each the first operation of its name (as `setE`). The interns depend only on the dump, not on
the field order. -/
def setHMk (anonH lzH : Handle) (d : PDump) : SB PinSetH := do
  let tc ← lift (·.internSMk d.toolchain)
  let hs ← d.ops.mapM (opHMk anonH lzH)
  let sel ← need (opOrder.mapM fun n => hs.find? (·.op == n))
  pure ⟨tc, sel.map (·.pin), sel.map (·.proofs), sel.map (·.typePins)⟩

end ConLecheX86.Model.Pins

namespace ConLecheX86.Model.Builtin

/-- **One step on the store**. -/
def stepHMk (strs : List UInt8) (r : BiSt) (s : BiStep) : Option BiSt :=
  if cBIH ≤ s.dst then none else
  let put : Option (Handle × Store) → Option BiSt := fun x =>
    x.map fun (h, st) => { r with st := st, H := upd r.H s.dst h }
  let rd := rdS r.H
  match s.op with
  | 1 => do let x ← strOf strs s.a s.b; put (r.st.internSMk x)
  | 2 => put r.st.mkNAnon
  | 3 => do let p ← rd s.a; let x ← rd s.b; put (r.st.mkNStr p x)
  | 4 => put r.st.mkLZero
  | 5 => do let u ← rd s.a; put (r.st.mkLSucc u)
  | 6 => do let u ← rd s.a; let v ← rd s.b; put (r.st.mkLMax u v)
  | 7 => do let n ← rd s.a; put (r.st.mkLParam n)
  | 8 => do
    let hs ← if s.a + s.b ≤ cBIH then rdList r.H s.a s.b else none
    put (r.st.internLsMk hs)
  | 9 => do let u ← rd s.a; put (r.st.mkSort u)
  | 10 => do let n ← rd s.a; let us ← rd s.b; put (r.st.mkConst n us)
  | 11 => put (r.st.mkBVar s.a)
  | 12 => do let t ← rd s.b; put (r.st.mkFVar s.a t)
  | 13 => do let f ← rd s.a; let x ← rd s.b; put (r.st.mkApp f x)
  | 14 => do let t ← rd s.a; let x ← rd s.b; put (r.st.mkLam t x)
  | 15 => do let t ← rd s.a; let x ← rd s.b; put (r.st.mkForallE t x)
  | 16 => do let h ← rd s.a; some { r with H := upd r.H s.dst h }
  | 17 => some { r with H := upd r.H s.dst s.a }
  | 18 => do
    let h ← rd s.a
    if s.b ≤ 255 then some { r with flags := (h, s.b) :: r.flags } else none
  | 19 => do let n ← rd s.a; let e ← rd s.b; put (r.st.mkProj n 0 e)
  | 20 => put (r.st.mkNatLit (s.a + s.b))
  | _ => none

end ConLecheX86.Model.Builtin

namespace ConLecheX86.Link

open ConLecheX86.Model.Store

theorem encodeSMk_spec {st st' : Store} {x : String} {h : Handle} (hwf : st.WF)
    (he : st.encodeSMk x = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeS h = some x :=
  internSMk_spec hwf he

theorem encodeNMk_spec {st st' : Store} {n : Name} {h : Handle} (hwf : st.WF)
    (he : st.encodeNMk n = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeN h = some n := by
  induction n generalizing st st' h with
  | anonymous => exact mkNAnon_spec hwf he
  | str p x ih =>
    rw [encodeNMk] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hp, st1⟩, h1, ⟨hx, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, x1, d1⟩ := ih hwf h1
    obtain ⟨w2, x2, d2⟩ := encodeSMk_spec w1 h2
    obtain ⟨w3, x3, d3⟩ := mkNStr_spec w2 (decodeN_ext x2 d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | num p k ih =>
    rw [encodeNMk] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hp, st1⟩, h1, h2⟩ := he
    obtain ⟨w1, x1, d1⟩ := ih hwf h1
    obtain ⟨w2, x2, d2⟩ := mkNNum_spec w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩

end ConLecheX86.Link

namespace ConLecheX86.Link

open ConLecheX86.Model.Store ConLecheX86.Model.Pins

/-- **One entry interned** agrees with the entry's value. -/
theorem entHMk_spec {anonH lzH : Handle} {st st' : Store} {tH : Array HVal} {tE : Array PVal}
    {en : PEnt} {v : HVal}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hT : TRel st tH tE)
    (h : entHMk anonH lzH tH en st = some (v, st')) :
    st'.WF ∧ Ext st st' ∧ ∃ w, entE tE en = some w ∧ VRel st' v w := by
  cases en with
  | ns p s =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hp, _, ⟨hgp, rfl⟩, hs, st2, h2, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dp⟩ := getNH_rel hT hin hgp
    obtain ⟨w2, x2, ds⟩ := internSMk_spec hwf h2
    obtain ⟨w3, x3, d3⟩ := mkNStr_spec w2 (decodeN_ext x2 dp) ds h3
    exact ⟨w3, x2.trans x3, .n (.str x s), by simp only [entE, hx, Option.map_some], d3⟩
  | nn p i =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hp, _, ⟨hgp, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dp⟩ := getNH_rel hT hin hgp
    obtain ⟨w3, x3, d3⟩ := mkNNum_spec hwf dp h3
    exact ⟨w3, x3, .n (.num x i), by simp only [entE, hx, Option.map_some], d3⟩
  | ls u =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨w3, x3, d3⟩ := mkLSucc_spec hwf du h3
    exact ⟨w3, x3, .l (.succ x), by simp only [entE, hx, Option.map_some], d3⟩
  | lM u v =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hv, _, ⟨hgv, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨y, hy, dv⟩ := getLH_rel hT hin hgv
    obtain ⟨w3, x3, d3⟩ := mkLMax_spec hwf du dv h3
    exact ⟨w3, x3, .l (.max x y), by simp only [entE, hx, hy, opt2], d3⟩
  | lI u v =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hv, _, ⟨hgv, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨y, hy, dv⟩ := getLH_rel hT hin hgv
    obtain ⟨w3, x3, d3⟩ := mkLIMax_spec hwf du dv h3
    exact ⟨w3, x3, .l (.imax x y), by simp only [entE, hx, hy, opt2], d3⟩
  | lp n =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hn', _, ⟨hgn, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dn⟩ := getNH_rel hT hin hgn
    obtain ⟨w3, x3, d3⟩ := mkLParam_spec hwf dn h3
    exact ⟨w3, x3, .l (.param x), by simp only [entE, hx, Option.map_some], d3⟩
  | b i =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨w3, x3, d3⟩ := mkBVar_spec hwf h3
    exact ⟨w3, x3, .e (.bvar i), rfl, d3⟩
  | f i ty =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨w3, x3, d3⟩ := mkFVar_spec hin.ctx hwf dt h3
    exact ⟨w3, x3, .e (.fvar i x), by simp only [entE, hx, Option.map_some], d3⟩
  | s u =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨w3, x3, d3⟩ := mkSort_spec hwf du h3
    exact ⟨w3, x3, .e (.sort x), by simp only [entE, hx, Option.map_some], d3⟩
  | c n us =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hn', _, ⟨hgn, rfl⟩, hus, _, ⟨hgus, rfl⟩, hl, st2, h2, hc, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dn⟩ := getNH_rel hT hin hgn
    obtain ⟨ls, hls, dls⟩ := mapM_getLH_rel hT hin hgus
    obtain ⟨w2, x2, d2⟩ := internLsMk_spec hwf dls h2
    obtain ⟨w3, x3, d3⟩ := mkConst_spec w2 (decodeN_ext x2 dn) d2 h3
    exact ⟨w3, x2.trans x3, .e (.const x ls), by simp only [entE, hx, hls, opt2], d3⟩
  | a f a' =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hf, _, ⟨hgf, rfl⟩, ha, _, ⟨hga, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, df⟩ := getEH_rel hT hgf
    obtain ⟨y, hy, da⟩ := getEH_rel hT hga
    obtain ⟨w3, x3, d3⟩ := mkApp_spec hwf df da h3
    exact ⟨w3, x3, .e (.app x y), by simp only [entE, hx, hy, opt2], d3⟩
  | lam ty b =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, db⟩ := getEH_rel hT hgb
    obtain ⟨w3, x3, d3⟩ := mkLam_spec hwf dt db h3
    exact ⟨w3, x3, .e (.lam x y), by simp only [entE, hx, hy, opt2], d3⟩
  | fa ty b =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, db⟩ := getEH_rel hT hgb
    obtain ⟨w3, x3, d3⟩ := mkForallE_spec hwf dt db h3
    exact ⟨w3, x3, .e (.forallE x y), by simp only [entE, hx, hy, opt2], d3⟩
  | le ty v b =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hv, _, ⟨hgv, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, dv⟩ := getEH_rel hT hgv
    obtain ⟨z, hz, db⟩ := getEH_rel hT hgb
    obtain ⟨w3, x3, d3⟩ := mkLetE_spec hwf dt dv db h3
    exact ⟨w3, x3, .e (.letE x y z), by simp only [entE, hx, hy, hz, opt3], d3⟩
  | ln v =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨w3, x3, d3⟩ := mkNatLit_spec hwf h3
    exact ⟨w3, x3, .e (.lit (.natVal v)), rfl, d3⟩
  | lstr s =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hs, st2, h2, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨w2, x2, ds⟩ := internSMk_spec hwf h2
    obtain ⟨w3, x3, d3⟩ := mkStrLit_spec w2 ds h3
    exact ⟨w3, x2.trans x3, .e (.lit (.strVal s)), rfl, d3⟩
  | p sn i e =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hs, _, ⟨hgs, rfl⟩, he, _, ⟨hge, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, ds⟩ := getNH_rel hT hin hgs
    obtain ⟨y, hy, de⟩ := getEH_rel hT hge
    obtain ⟨w3, x3, d3⟩ := mkProj_spec hwf ds de h3
    exact ⟨w3, x3, .e (.proj x i y), by simp only [entE, hx, hy, opt2], d3⟩

/-- **One operation interned decodes to its values**, keeps its name (in the form `sb_mapM_spec` takes). -/
theorem opHMk_specI {anonH lzH : Handle} {o : POp} {st st' : Store} {r : OpH}
    (hI : st.WF ∧ InlineOK st anonH lzH) (hr : opHMk anonH lzH o st = some (r, st')) :
    (st'.WF ∧ InlineOK st' anonH lzH) ∧ Ext st st' ∧
      ∃ c, (opE o).map (o.op, ·) = some c ∧ (decOp st' r).map (r.op, ·) = some c := by
  unfold opHMk at hr
  obtain ⟨u, st0, h0, hr1⟩ := sb_bind_eq_some.1 hr
  obtain ⟨-, rfl⟩ := need_eq_some.1 h0
  obtain ⟨pin, st1, h1, hr2⟩ := sb_bind_eq_some.1 hr1
  obtain ⟨proofs, st2, h2, hr3⟩ := sb_bind_eq_some.1 hr2
  obtain ⟨tps, st3, h3, hr4⟩ := sb_bind_eq_some.1 hr3
  obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 hr4
  obtain ⟨⟨w1, hin1⟩, x1, pinE, hpinE, d1⟩ := blobH_specI hI h1
  obtain ⟨⟨w2, hin2⟩, x2, proofsE, hproofsE, d2⟩ :=
    sb_mapM_spec (I := fun s => s.WF ∧ InlineOK s anonH lzH) (D := Store.decodeE)
      (f := blobH anonH lzH) (g := blobE)
      (fun hx hd => decodeE_ext hx hd) (fun hI' hb' => blobH_specI hI' hb') ⟨w1, hin1⟩ h2
  obtain ⟨⟨w3, hin3⟩, x3, tpsE, htpsE, d3⟩ :=
    sb_mapM_spec (I := fun s => s.WF ∧ InlineOK s anonH lzH)
      (D := fun (s : Store) (ne : Handle × Handle) => match ne with
        | (n, e) => opt2 Prod.mk (s.decodeN n) (s.decodeE e))
      (g := fun (sb : String × PBlob) => match sb with | (s, bl) => opt2 Prod.mk (nameOfStr s) (blobE bl))
      (fun hx hd => decTP_ext hx _ _ hd)
      (by
        intro sb s1 s2 r1 hI1 hr1
        obtain ⟨str, bl⟩ := sb
        simp only [sb_bind_eq_some, sb_pure_eq_some, need_eq_some, nameHMk, lift_apply] at hr1
        obtain ⟨n, _, ⟨hn, rfl⟩, hnh, s3, h5, hb, s4, h6, rfl, rfl⟩ := hr1
        obtain ⟨w5, x5, d5⟩ := encodeNMk_spec hI1.1 h5
        obtain ⟨⟨w6, hin6⟩, x6, e, he, d6⟩ := blobH_specI ⟨w5, hI1.2.ext x5⟩ h6
        exact ⟨⟨w6, hin6⟩, x5.trans x6, (n, e), by simp only [hn, he, opt2],
          by simp only [decodeN_ext x6 d5, d6, opt2]⟩)
      ⟨w2, hin2⟩ h3
  refine ⟨⟨w3, hin3⟩, x1.trans (x2.trans x3), (o.op, (pinE, proofsE, tpsE)), ?_, ?_⟩
  · unfold opE
    simp only [hpinE, hproofsE, htpsE, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.map_some]
  · unfold decOp
    simp only [decodeE_ext (x2.trans x3) d1, mapM_decodeE_ext x3 d2, d3, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Option.map_some]

/-- **A variant interned decodes to the variant's value.** -/
theorem setHMk_spec {anonH lzH : Handle} {st st' : Store} {d : PDump} {p : PinSetH}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hs : setHMk anonH lzH d st = some (p, st')) :
    st'.WF ∧ Ext st st' ∧ ∃ x, setE d = some x ∧ decSet st' p = some x := by
  unfold setHMk at hs
  obtain ⟨tc, st1, h1, hs1⟩ := sb_bind_eq_some.1 hs
  obtain ⟨hops, st2, h2, hs2⟩ := sb_bind_eq_some.1 hs1
  obtain ⟨sel, st3, h3, hs3⟩ := sb_bind_eq_some.1 hs2
  obtain ⟨hsel, rfl⟩ := need_eq_some.1 h3
  obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 hs3
  rw [lift_apply] at h1
  obtain ⟨w1, x1, d1⟩ := internSMk_spec hwf h1
  obtain ⟨⟨w2, _⟩, x2, cs, hE, hD⟩ :=
    sb_mapM_spec (I := fun s => s.WF ∧ InlineOK s anonH lzH)
      (D := fun (s : Store) (r : OpH) => (decOp s r).map (r.op, ·))
      (f := opHMk anonH lzH) (g := fun (o : POp) => (opE o).map (o.op, ·))
      (fun hx hd => by
        rename_i s s' r c
        cases hh : decOp s r with
        | none => rw [hh] at hd; cases hd
        | some v => rw [hh] at hd; rw [decOp_ext hx hh]; exact hd)
      (fun hI hb => opHMk_specI hI hb) ⟨w1, hin.ext x1⟩ h2
  obtain ⟨ops, vs, hops', hvs, hsel'⟩ := picks_spec (anonH := anonH) (lzH := lzH) hE hD hsel
  have hlen : vs.length = 11 := (pins_mapM_some_length hvs).trans (pins_mapM_some_length hops')
  obtain ⟨x, hx⟩ := mkSet_some (tc := d.toolchain) (pins := vs.map (·.1))
    (proofs := vs.map (·.2.1)) (tps := vs.map (·.2.2)) (by simp [hlen]) (by simp [hlen]) (by simp [hlen])
  refine ⟨w2, x1.trans x2, x, ?_, ?_⟩
  · unfold setE
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    refine ⟨ops, hops', vs.map (·.1), ?_, vs.map (·.2.1), ?_, vs.map (·.2.2), ?_, hx⟩
    · refine mapM_proj (f := opE) (fun o v hv => ?_) hvs
      unfold opE at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact ha
    · refine mapM_proj (f := opE) (fun o v hv => ?_) hvs
      unfold opE at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact hb
    · refine mapM_proj (f := opE) (fun o v hv => ?_) hvs
      unfold opE at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact hc
  · unfold decSet
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    refine ⟨d.toolchain, decodeS_ext x2 d1, vs.map (·.1), ?_, vs.map (·.2.1), ?_, vs.map (·.2.2), ?_, hx⟩
    · rw [mapM_map']
      refine mapM_proj (f := decOp _) (fun r v hv => ?_) hsel'
      unfold decOp at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact ha
    · rw [mapM_map']
      refine mapM_proj (f := decOp _) (fun r v hv => ?_) hsel'
      unfold decOp at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact hb
    · rw [mapM_map']
      refine mapM_proj (f := decOp _) (fun r v hv => ?_) hsel'
      unfold decOp at hv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hv
      exact hc

namespace PinsG

theorem grows_internSMk {st st' : Store} {x : String} {h : Handle} (hwf : st.WF)
    (hi : st.internSMk x = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeS h = some x :=
  have h3 := internSMk_spec hwf hi
  ⟨h3.1, Kept.internMk_grows (v := .s x) hwf trivial hi, h3.2.2⟩

/-- M1's `encodeN` grows the store (induction on the name, as `encodeN_spec`). -/
theorem grows_encodeNMk {st st' : Store} {n : Name} {h : Handle} (hwf : st.WF)
    (he : st.encodeNMk n = some (h, st')) :
    st'.WF ∧ Kept.Grows st st' ∧ st'.decodeN h = some n := by
  induction n generalizing st st' h with
  | anonymous => exact grows_mkNAnon hwf he
  | str p x ih =>
    rw [encodeNMk] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hp, st1⟩, h1, ⟨hx, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, g1, d1⟩ := ih hwf h1
    obtain ⟨w2, g2, d2⟩ := grows_internSMk w1 h2
    obtain ⟨w3, g3, d3⟩ := grows_mkNStr w2 (decodeN_ext g2.ext d1) d2 h3
    exact ⟨w3, (g1.trans g2).trans g3, d3⟩
  | num p k ih =>
    rw [encodeNMk] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hp, st1⟩, h1, h2⟩ := he
    obtain ⟨w1, g1, d1⟩ := ih hwf h1
    obtain ⟨w2, g2, d2⟩ := grows_mkNNum w1 d1 h2
    exact ⟨w2, g1.trans g2, d2⟩

/-- **One entry interned grows the store.** -/
theorem entHMk_grows {anonH lzH : Handle} {st st' : Store} {tH : Array HVal} {tE : Array PVal}
    {en : PEnt} {v : HVal}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hT : TRel st tH tE)
    (h : entHMk anonH lzH tH en st = some (v, st')) : Kept.Grows st st' := by
  cases en with
  | ns p s =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hp, _, ⟨hgp, rfl⟩, hs, st2, h2, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dp⟩ := getNH_rel hT hin hgp
    obtain ⟨w2, g2, ds⟩ := grows_internSMk hwf h2
    exact g2.trans (grows_mkNStr w2 (decodeN_ext g2.ext dp) ds h3).2.1
  | nn p i =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hp, _, ⟨hgp, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dp⟩ := getNH_rel hT hin hgp
    exact (grows_mkNNum hwf dp h3).2.1
  | ls u =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    exact (grows_mkLSucc hwf du h3).2.1
  | lM u v =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hv, _, ⟨hgv, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨y, hy, dv⟩ := getLH_rel hT hin hgv
    exact (grows_mkLMax hwf du dv h3).2.1
  | lI u v =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hv, _, ⟨hgv, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    obtain ⟨y, hy, dv⟩ := getLH_rel hT hin hgv
    exact (grows_mkLIMax hwf du dv h3).2.1
  | lp n =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hn', _, ⟨hgn, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dn⟩ := getNH_rel hT hin hgn
    exact (grows_mkLParam hwf dn h3).2.1
  | b i =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hn, st3, h3, rfl, rfl⟩ := h
    exact (grows_mkBVar hwf h3).2.1
  | f i ty =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    exact Kept.intern_grows (v := .e (.fvar i ht)) hwf (by simp only [KidsOK, dt, Option.isSome_some]) (mkFVar_ok h3).2
  | s u =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hu, _, ⟨hgu, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, du⟩ := getLH_rel hT hin hgu
    exact (grows_mkSort hwf du h3).2.1
  | c n us =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hn', _, ⟨hgn, rfl⟩, hus, _, ⟨hgus, rfl⟩, hl, st2, h2, hc, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dn⟩ := getNH_rel hT hin hgn
    obtain ⟨ls, hls, dls⟩ := mapM_getLH_rel hT hin hgus
    obtain ⟨w2, g2, d2⟩ := grows_internLsMk hwf dls h2
    exact g2.trans (grows_mkConst w2 (decodeN_ext g2.ext dn) d2 h3).2.1
  | a f a' =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hf, _, ⟨hgf, rfl⟩, ha, _, ⟨hga, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, df⟩ := getEH_rel hT hgf
    obtain ⟨y, hy, da⟩ := getEH_rel hT hga
    exact (grows_mkApp hwf df da h3).2.1
  | lam ty b =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, db⟩ := getEH_rel hT hgb
    exact (grows_mkLam hwf dt db h3).2.1
  | fa ty b =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, db⟩ := getEH_rel hT hgb
    exact (grows_mkForallE hwf dt db h3).2.1
  | le ty v b =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨ht, _, ⟨hgt, rfl⟩, hv, _, ⟨hgv, rfl⟩, hb, _, ⟨hgb, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, dt⟩ := getEH_rel hT hgt
    obtain ⟨y, hy, dv⟩ := getEH_rel hT hgv
    obtain ⟨z, hz, db⟩ := getEH_rel hT hgb
    exact (grows_mkLetE hwf dt dv db h3).2.1
  | ln v =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hn, st3, h3, rfl, rfl⟩ := h
    exact (grows_mkNatLit hwf h3).2.1
  | lstr s =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, lift_apply] at h
    obtain ⟨hs, st2, h2, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨w2, g2, ds⟩ := grows_internSMk hwf h2
    exact g2.trans (grows_mkStrLit w2 ds h3).2.1
  | p sn i e =>
    simp only [entHMk, sb_bind_eq_some, sb_pure_eq_some, need_eq_some, lift_apply] at h
    obtain ⟨hs, _, ⟨hgs, rfl⟩, he, _, ⟨hge, rfl⟩, hn, st3, h3, rfl, rfl⟩ := h
    obtain ⟨x, hx, ds⟩ := getNH_rel hT hin hgs
    obtain ⟨y, hy, de⟩ := getEH_rel hT hge
    exact (grows_mkProj hwf ds de h3).2.1

/-- **One operation interned grows the store** (in the form `sb_mapM_grows` takes). -/
theorem opHMk_growsI {anonH lzH : Handle} {o : POp} {st st' : Store} {r : OpH}
    (hI : st.WF ∧ InlineOK st anonH lzH) (hr : opHMk anonH lzH o st = some (r, st')) :
    (st'.WF ∧ InlineOK st' anonH lzH) ∧ Kept.Grows st st' := by
  unfold opHMk at hr
  obtain ⟨u, st0, h0, hr1⟩ := sb_bind_eq_some.1 hr
  obtain ⟨-, rfl⟩ := need_eq_some.1 h0
  obtain ⟨pin, st1, h1, hr2⟩ := sb_bind_eq_some.1 hr1
  obtain ⟨proofs, st2, h2, hr3⟩ := sb_bind_eq_some.1 hr2
  obtain ⟨tps, st3, h3, hr4⟩ := sb_bind_eq_some.1 hr3
  obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 hr4
  obtain ⟨hI1, g1⟩ := blobH_growsI hI h1
  obtain ⟨hI2, g2⟩ := sb_mapM_grows (I := fun s => s.WF ∧ InlineOK s anonH lzH)
    (f := blobH anonH lzH) (fun hI' hb' => blobH_growsI hI' hb') hI1 h2
  obtain ⟨hI3, g3⟩ := sb_mapM_grows (I := fun s => s.WF ∧ InlineOK s anonH lzH)
    (by
      intro sb s1 s2 r1 hI1 hr1
      obtain ⟨str, bl⟩ := sb
      simp only [sb_bind_eq_some, sb_pure_eq_some, need_eq_some, nameHMk, lift_apply] at hr1
      obtain ⟨n, _, ⟨hn, rfl⟩, hnh, s3, h5, hb, s4, h6, rfl, rfl⟩ := hr1
      obtain ⟨w5, g5, -⟩ := grows_encodeNMk hI1.1 h5
      obtain ⟨hI6, g6⟩ := blobH_growsI ⟨w5, hI1.2.ext g5.ext⟩ h6
      exact ⟨hI6, g5.trans g6⟩)
    hI2 h3
  exact ⟨hI3, g1.trans (g2.trans g3)⟩

end PinsG

open PinsG in
/-- One variant interned only grows the store. -/
theorem setHMk_grows {anonH lzH : Handle} {st st' : Store} {d : PDump} {p : PinSetH}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hs : setHMk anonH lzH d st = some (p, st')) :
    Kept.Grows st st' := by
  unfold setHMk at hs
  obtain ⟨tc, st1, h1, hs1⟩ := sb_bind_eq_some.1 hs
  obtain ⟨hops, st2, h2, hs2⟩ := sb_bind_eq_some.1 hs1
  obtain ⟨sel, st3, h3, hs3⟩ := sb_bind_eq_some.1 hs2
  obtain ⟨-, rfl⟩ := need_eq_some.1 h3
  obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 hs3
  rw [lift_apply] at h1
  obtain ⟨w1, g1, -⟩ := grows_internSMk hwf h1
  obtain ⟨-, g2⟩ := sb_mapM_grows (I := fun s => s.WF ∧ InlineOK s anonH lzH)
    (f := opHMk anonH lzH) (fun hI hb => opHMk_growsI hI hb) ⟨w1, hin.ext g1.ext⟩ h2
  exact g1.trans g2

end ConLecheX86.Link

namespace ConLecheX86.Link.NatPins

open ConLecheX86.Model.Store ConLecheX86.Model.NatPins

/-- One pin variant interned keeps the store well formed and only grows it (M6's `setH_grows`, with the
invariant it carries kept; by `delta`, no equation lemma of M6's definition made here). -/
theorem setHMk_wfGrows {anonH lzH : Handle} {st st' : Store} {d : Pins.PDump} {p : Pins.PinSetH}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hs : Pins.setHMk anonH lzH d st = some (p, st')) :
    st'.WF ∧ Kept.Grows st st' := by
  delta Pins.setHMk at hs
  obtain ⟨tc, st1, h1, hs1⟩ := sb_bind_eq_some.1 hs
  obtain ⟨hops, st2, h2, hs2⟩ := sb_bind_eq_some.1 hs1
  obtain ⟨sel, st3, h3, hs3⟩ := sb_bind_eq_some.1 hs2
  obtain ⟨-, rfl⟩ := need_eq_some.1 h3
  obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 hs3
  rw [lift_apply] at h1
  obtain ⟨w1, g1, -⟩ := PinsG.grows_internSMk hwf h1
  obtain ⟨⟨w2, -⟩, g2⟩ := PinsG.sb_mapM_grows (I := fun s => s.WF ∧ InlineOK s anonH lzH)
    (f := Pins.opHMk anonH lzH) (fun hI hb => PinsG.opHMk_growsI hI hb) ⟨w1, hin.ext g1.ext⟩ h2
  exact ⟨w2, g1.trans g2⟩

end ConLecheX86.Link.NatPins

namespace ConLecheX86.Link

open ConLecheX86.Model.Store ConLecheX86.Model.Builtin

/-- **One step**: the model step and the ghost step, both successful, keep the agreement; the store grows. -/
theorem stepHMk_spec {strs : List UInt8} {r r' : BiSt} {g g' : BG} {s : BiStep}
    (hC : r.st.ctx = []) (hwf : r.st.WF) (hR : Rel r.st r.H g.H) (hF : FRel r.st r.flags g.flags)
    (hm : stepHMk strs r s = some r') (hg : stepG strs g s = some g') :
    r'.st.WF ∧ Kept.Grows r.st r'.st ∧ Rel r'.st r'.H g'.H ∧ FRel r'.st r'.flags g'.flags := by
  obtain ⟨op, dst, a, b⟩ := s
  unfold stepHMk at hm
  unfold stepG at hg
  dsimp only at hm hg
  split at hm
  · cases hm
  rename_i hdst
  simp only [hdst, ↓reduceIte] at hg
  split at hm
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨x, hx, hg⟩ := hg
    cases hg
    simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := internSMk_spec hwf hmk
    exact put_ok hR hF hwf' (Kept.internMk_grows (v := .s x) hwf trivial hmk) hd
  ·
    simp only at hg
    cases hg
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkNAnon_spec hwf hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .n .anonymous) hwf trivial hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨p, hp, x, hx, hg⟩ := hg
    cases hg
    obtain ⟨ph, hph, hdp⟩ := rel_gN hR hp
    obtain ⟨xh, hxh, hdx⟩ := rel_gS hR hx
    simp only [hph, hxh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkNStr_spec hwf hdp hdx hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .n (.str ph xh)) hwf
      (by simp only [KidsOK, hdp, hdx, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only at hg
    cases hg
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkLZero_spec hwf hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .l .zero) hwf trivial hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨u, hu, hg⟩ := hg
    cases hg
    obtain ⟨uh, huh, hdu⟩ := rel_gL hR hu
    simp only [huh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkLSucc_spec hwf hdu hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .l (.succ uh)) hwf
      (by simp only [KidsOK, hdu, Option.isSome_some]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨u, hu, v, hv, hg⟩ := hg
    cases hg
    obtain ⟨uh, huh, hdu⟩ := rel_gL hR hu
    obtain ⟨vh, hvh, hdv⟩ := rel_gL hR hv
    simp only [huh, hvh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkLMax_spec hwf hdu hdv hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .l (.max uh vh)) hwf
      (by simp only [KidsOK, hdu, hdv, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨n, hn, hg⟩ := hg
    cases hg
    obtain ⟨nh, hnh, hdn⟩ := rel_gN hR hn
    simp only [hnh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkLParam_spec hwf hdn hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .l (.param nh)) hwf
      (by simp only [KidsOK, hdn, Option.isSome_some]) hmk) hd
  ·
    by_cases hab : a + b ≤ cBIH
    · simp only [hab, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      obtain ⟨us, hus, hg⟩ := hg
      cases hg
      obtain ⟨hs, hhs, hdl⟩ := rel_gLlist hR (a + ·) (List.range b) hus
      simp only [hab, ↓reduceIte, rdList, hhs, Option.bind_eq_bind, Option.bind_some,
        Option.map_eq_some_iff] at hm
      obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
      obtain ⟨hwf', -, hd⟩ := internLsMk_spec hwf hdl hmk
      have hk : r.st.KidsOK (.ls hs) := by
        have h0 := decodeLList_isSome r.st hs
        rw [hdl] at h0
        exact List.all_eq_true.mp h0.symm
      exact put_ok hR hF hwf' (Kept.internMk_grows (v := .ls hs) hwf hk hmk) hd
    · simp only [hab, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      simp at hg
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨u, hu, hg⟩ := hg
    cases hg
    obtain ⟨uh, huh, hdu⟩ := rel_gL hR hu
    simp only [huh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkSort_spec hwf hdu hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.sort uh)) hwf
      (by simp only [KidsOK, hdu, Option.isSome_some]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨n, hn, us, hus, hg⟩ := hg
    cases hg
    obtain ⟨nh, hnh, hdn⟩ := rel_gN hR hn
    obtain ⟨ush, hush, hdus⟩ := rel_gLs hR hus
    simp only [hnh, hush, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkConst_spec hwf hdn hdus hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.const nh ush)) hwf
      (by simp only [KidsOK, hdn, hdus, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only at hg
    cases hg
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkBVar_spec hwf hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.bvar a)) hwf trivial hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨t, ht, hg⟩ := hg
    cases hg
    obtain ⟨th, hth, hdt⟩ := rel_gE hR ht
    simp only [hth, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkFVar_spec hC hwf hdt hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.fvar a th)) hwf
      (by simp only [KidsOK, hdt, Option.isSome_some]) (mkFVar_ok hmk).2) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨f, hf, x, hx, hg⟩ := hg
    cases hg
    obtain ⟨fh, hfh, hdf⟩ := rel_gE hR hf
    obtain ⟨xh, hxh, hdx⟩ := rel_gE hR hx
    simp only [hfh, hxh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkApp_spec hwf hdf hdx hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.app fh xh)) hwf
      (by simp only [KidsOK, hdf, hdx, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨t, ht, x, hx, hg⟩ := hg
    cases hg
    obtain ⟨th, hth, hdt⟩ := rel_gE hR ht
    obtain ⟨xh, hxh, hdx⟩ := rel_gE hR hx
    simp only [hth, hxh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkLam_spec hwf hdt hdx hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.lam th xh)) hwf
      (by simp only [KidsOK, hdt, hdx, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨t, ht, x, hx, hg⟩ := hg
    cases hg
    obtain ⟨th, hth, hdt⟩ := rel_gE hR ht
    obtain ⟨xh, hxh, hdx⟩ := rel_gE hR hx
    simp only [hth, hxh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkForallE_spec hwf hdt hdx hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.forallE th xh)) hwf
      (by simp only [KidsOK, hdt, hdx, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨v, hv, hg⟩ := hg
    cases hg
    obtain ⟨vh, hvh, hdv⟩ := rel_rd hR hv
    simp only [hvh, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
    subst hm
    exact ⟨hwf, Kept.Grows.refl _, upd_rel hR hdv, hF⟩
  ·
    simp only at hg
    cases hg
    cases hm
    exact ⟨hwf, Kept.Grows.refl _, upd_rel hR (v := .r a) rfl, hF⟩
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨n, hn, hg⟩ := hg
    obtain ⟨nh, hnh, hdn⟩ := rel_gN hR hn
    by_cases hb : b ≤ 255
    · simp only [hb, ↓reduceIte] at hg
      cases hg
      simp only [hnh, hb, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at hm
      subst hm
      exact ⟨hwf, Kept.Grows.refl _, hR, ⟨hdn, rfl⟩, hF⟩
    · simp only [hb, ↓reduceIte] at hg
      cases hg
  ·
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨n, hn, e, he, hg⟩ := hg
    cases hg
    obtain ⟨nh, hnh, hdn⟩ := rel_gN hR hn
    obtain ⟨eh, heh, hde⟩ := rel_gE hR he
    simp only [hnh, heh, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkProj_spec hwf hdn hde hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.proj nh 0 eh)) hwf
      (by simp only [KidsOK, hdn, hde, Option.isSome_some, and_self]) hmk) hd
  ·
    simp only at hg
    cases hg
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨⟨h, st'⟩, hmk, rfl⟩ := hm
    obtain ⟨hwf', -, hd⟩ := mkNatLit_spec hwf hmk
    exact put_ok hR hF hwf' (Kept.intern_grows (v := .e (.natLit (a + b))) hwf trivial hmk) hd
  ·
    cases hm

end ConLecheX86.Link
