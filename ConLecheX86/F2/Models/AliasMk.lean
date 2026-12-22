module

public import ConLecheX86.M1.LinkLit
public import ConLecheX86.M1.LinkIntern
public import ConLecheX86.M2.ResOK
public import ConLecheX86.M3a.LevelGrowLink
public import ConLecheX86.M3a.LevelInstLink
public import ConLecheX86.M3a.IotaPartsLink
public import ConLecheX86.M5.Parse

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Model.Store

def internMk (st : Store) (v : Node) : Option (Handle × Store) := st.intern v
@[inline] def internEMk (st : Store) (v : NodeE) : Option (Handle × Store) := st.internMk (.e v)
@[inline] def internLsMk (st : Store) (us : List Handle) : Option (Handle × Store) := st.internMk (.ls us)
@[inline] def internSMk (st : Store) (x : String) : Option (Handle × Store) := st.internMk (.s x)
@[inline] def internBMk (st : Store) (b : ByteArray) : Option (Handle × Store) := st.internMk (bytesNode b)
@[inline] def mkNatLitMk (st : Store) (v : Nat) := st.internEMk (.natLit v)

end ConLecheX86.Model.Store

namespace ConLecheX86.Model.Red

@[inline] def mkEMk (v : NodeE) : RM Handle := runW (·.internEMk v)

end ConLecheX86.Model.Red

namespace ConLecheX86.Link

open ConLecheX86.Model.Store

theorem internMk_spec {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.internMk v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.node? h = some v ∧ (st' = st ∨ h = st.top) :=
  intern_spec hwf hk hi

theorem internLsMk_spec {st st' : Store} {hs : List Handle} {h : Handle} {lus : List Level}
    (hwf : st.WF) (hd : st.decodeLList hs = some lus) (hi : st.internLsMk hs = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeLs h = some lus :=
  internLs_spec hwf hd hi

theorem internSMk_spec {st st' : Store} {x : String} {h : Handle} (hwf : st.WF)
    (hi : st.internSMk x = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeS h = some x :=
  internS_spec hwf hi

theorem internBMk_spec {st st' : Store} {b : ByteArray} {h : Handle} (hwf : st.WF)
    (hi : st.internBMk b = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeB h = some b :=
  internB_spec hwf hi

theorem mkNatLitMk_spec {st st' : Store} {v h : Nat} (hwf : st.WF)
    (hi : st.mkNatLitMk v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.natVal v)) :=
  mkNatLit_spec hwf hi

end ConLecheX86.Link

namespace ConLecheX86.Link.Kept

open ConLeche.Verify ConLecheX86.Model.Store ConLecheX86.Link

theorem internMk_fields {st st' : Store} {v : Node} {h : Handle} (hi : st.internMk v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes :=
  intern_fields hi

theorem ResOK.internMk {st st' : Store} {env : Env} {v : Node} {h : Handle} (hwf : st.WF)
    (hR : ResOK env st) (hD : DeclRes st env) (hL : LitRes st env) (hk : st.KidsOK v)
    (hi : st.internMk v = some (h, st')) : ResOK env st' :=
  ResOK.intern hwf hR hD hL hk hi

theorem internMk_grows {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.internMk v = some (h, st')) : Grows st st' :=
  intern_grows hwf hk hi

end ConLecheX86.Link.Kept

namespace ConLecheX86.Link

open Std.WP
open scoped Lean.Order

namespace IP

variable {P env : Env} {fe : EnvV}

theorem internMk_runs {s₀ : RState} {v : Node} (hs : KOKL P env fe s₀) (hk : s₀.store.KidsOK v) :
    RunsA P env fe s₀ (Red.runW (fun st => st.internMk v))
      (fun st h => s₀.store.internMk v = some (h, st)) := by
  intro r s' hr
  obtain ⟨st', hi, rfl⟩ := runW_ok.mp hr
  obtain ⟨hwf', hx, -, -⟩ := internMk_spec hs.wf hk hi
  exact ⟨hs.grow hwf' (Kept.internMk_grows hs.wf hk hi), hx, hi⟩

end IP

end ConLecheX86.Link
