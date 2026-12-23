import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.M1.LinkHC
import ConLecheX86.M5.LinkEntries
import ConLecheX86.M5.PrepLink
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F10.FrMainFlagRead
import ConLecheX86.Prove.F10.FrMainPureC16

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F10.BiInit (NameW2)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (nflag KeyFlags)
open ConLecheX86.Prove.F1 (bytesU)

namespace ConLecheX86.F2.Prove.F10.FrMainC16
open_if_ns ConLecheX86.Prove.F10.FrMainC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.F2.Prove.F10.FrMain (b0 b1 b1f b2 b3 code)

/-- **The parse link on one stream** (a premise; M5's `parseStream_link` with the specification's reader): from
a well-formed store, a stream parsed from `startM` leaves a well-formed store that only grew, records that
decode, and the anonymous name's entry. -/
def StreamOK (room : Room) : Prop :=
  ∀ (st : Store) (p p' : PState) (b : List (BitVec 8)), st.WF2 → b.length < 2 ^ 64 → startMF2 st = .ok p →
    ConLecheX86.F2.Prove.F1.Lines.streamM room p (splitLines (bytesU b)) = .ok p' →
    p'.st.WF2 ∧ st ≤ p'.st ∧ ConLecheX86.Prove.F10.FrMainC16.AllDecD p' ∧ 1 ≤ p'.names.size

/-- **The parse link on the input** (a premise): `StreamOK` for the parse with the ids renumbered. -/
def StreamInOK (room : Room) : Prop :=
  ∀ (st : Store) (p p' : PState) (b : List (BitVec 8)), st.WF2 → b.length < 2 ^ 64 → startMF2 st = .ok p →
    InputM room p (splitLines (bytesU b)) p' →
    p'.st.WF2 ∧ st ≤ p'.st ∧ ConLecheX86.Prove.F10.FrMainC16.AllDecD p' ∧ 1 ≤ p'.names.size

def FRestart (F : ConLecheX86.F2.Prove.F1.PgView.RestFam) : Prop :=
  ∀ (p1 p2 : PState) (wi : F.Img), F.ok #[] p1 wi → startMF2 p1.st = .ok p2 → F.ok p1.decls p2 wi

/-! ## Helpers -/

theorem nw_name_eq : ConLecheX86.F2.Model.Layout.NW_NAME = 6 :=
  ConLecheX86.F2.Prove.F10.FrMainLayout.flag_byte.2.2.2.2.1

/-- The flag number of a decoded name, read from its node's word 2. -/
theorem fm_nflag_of {st : Store} {us : List (BitVec 32)} (hfl : FlagsOK st us) {h : Handle} {N : Name}
    (hN : st.decodeN h = some N) : nflag us h = (ConLecheX86.Link.flagOf N).toNat % 32 := by
  unfold nflag
  rw [show us.getD (h + 5) 0#32 = us.getD (h + 5) 0 from rfl, (hfl.1 h N hN).2]
  have hlt : (ConLecheX86.Link.flagOf N).toNat < 2 ^ 32 := by
    have := (ConLecheX86.Link.flagOf N).toNat_lt; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ## The facts -/

theorem flagsOK_of_bi {st : Store} {img : StoreImg2} {fl : List (Handle × Nat)} (hok : StoreImgOK2 st img)
    (hw2 : NameW2 st img.us (flagT fl))
    (hf : ∀ h n, st.decodeN h = some n → flagT fl h = (ConLecheX86.Link.flagOf n).toNat)
    (hin : ∀ n, ConLecheX86.Link.flagOf n ≠ 0 → ∃ h, st.decodeN h = some n) :
    FlagsOK st img.us := by
  refine ⟨fun h n hd => ?_, hin⟩
  obtain ⟨h4, h5⟩ := hw2 h (by rw [hd]; rfl)
  exact ⟨h4, by rw [h5, hf h n hd]⟩

theorem idsRoom_of {p : PState} {img : StoreImg2} {ids : IdImg} (h : ImgOK p img ids) (hn : 1 ≤ p.names.size) :
    IdsRoom ids := by
  have h1 := h.nm.size
  have h2 := h.nm.le
  exact ⟨h.nm.len, h.lv.len, h.ex.len, by omega, h.cap⟩

/-- The key name of prelude record `k` lies in the arena (DECL `w1`'s low half is its first name). -/
theorem w1name_live {pre : Array DeclH} {d : DeclImg} {st : Store} {img : StoreImg2} (hd : DeclsOK (#[] ++ pre) d)
    (hok : StoreImgOK2 st img) {k : Nat} (hk : k < pre.size) (hkey : KeyOK pre[k]) (hdec : (st.decD pre[k]).isSome) :
    ConLecheX86.Prove.F10.FrMainC16.w1name d k + ConLecheX86.F2.Model.Layout.NW_NAME ≤ img.us.length := by
  have e : (#[] ++ pre) = pre := by simp
  have hd' : DeclsOK pre d := e ▸ hd
  exact ConLecheX86.F2.Prove.F10.FrMainFlagRead.fm_units_of_decodeN hok (ConLecheX86.Prove.F10.FrMainC16.fm_names_dec hdec _ (ConLecheX86.Prove.F10.FrMainC16.fm_mem_of_keyH (ConLecheX86.Prove.F10.FrMainC16.fm_keyH_w1 (hd'.recs k hk) hkey)))

/-- **The keys after the check**: DECL holds the five prelude records `pre` (each `KeyOK`, decoding on `st1`), the
check found the flag number `j + 1` on record `j`'s name; the store grew to `st3`, whose image keeps the flags
(`FlagsOK`), and the input records `ds` decode there: then `keysH pre` succeeds and the flags answer the keys
on every name of `ds`. -/
theorem keys_of {pre ds : Array DeclH} {d1 : DeclImg} {st1 st3 : Store} {img1 img3 : StoreImg2}
    (hd1 : DeclsOK (#[] ++ pre) d1) (h5 : pre.size = 5) (hshape : ∀ r ∈ pre.toList, KeyOK r)
    (hok1 : StoreImgOK2 st1 img1) (hfl1 : FlagsOK st1 img1.us) (hdec1 : ∀ r ∈ pre.toList, (st1.decD r).isSome)
    (hchk : ∀ j < 5, nflag img1.us (ConLecheX86.Prove.F10.FrMainC16.w1name d1 j) = j + 1)
    (hle : st1 ≤ st3) (hok3 : StoreImgOK2 st3 img3) (hfl3 : FlagsOK st3 img3.us)
    (hdec3 : ∀ r ∈ ds.toList, (st3.decD r).isSome) :
    ∃ keys, keysH pre.toList = .ok keys ∧ KeyFlags img3.us keys ds := by
  have e : (#[] ++ pre) = pre := by simp
  have hd1' : DeclsOK pre d1 := e ▸ hd1
  have hkey : ∀ k (hk : k < pre.size), keyH pre[k] = some (ConLecheX86.Prove.F10.FrMainC16.w1name d1 k) := fun k hk =>
    ConLecheX86.Prove.F10.FrMainC16.fm_keyH_w1 (hd1'.recs k hk) (hshape _ (Array.getElem_mem_toList hk))
  have hall : ∀ r ∈ pre.toList, (keyH r).isSome := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    rw [Array.length_toList] at hk
    simp only [Array.getElem_toList]
    rw [hkey k hk]; rfl
  refine ⟨pre.toList.map fun r => (keyH r).getD 0, ConLecheX86.Prove.F10.FrMainC16.fm_keysH_ok hall, ?_⟩
  intro r hr n hn
  have hnd : (st3.decodeN n).isSome := ConLecheX86.Prove.F10.FrMainC16.fm_names_dec (hdec3 r hr) n hn
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.1 hnd
  refine ⟨nw_name_eq ▸ ConLecheX86.F2.Prove.F10.FrMainFlagRead.fm_units_of_decodeN hok3 hnd, fun k hk5 => ?_⟩
  have hk : k < pre.size := by omega
  have hkeys : (pre.toList.map fun r => (keyH r).getD 0)[k]? = some (ConLecheX86.Prove.F10.FrMainC16.w1name d1 k) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hk)]
    simp only [Array.getElem_toList, Option.map_some, hkey k hk, Option.getD_some]
  have hkn1 : (st1.decodeN (ConLecheX86.Prove.F10.FrMainC16.w1name d1 k)).isSome :=
    ConLecheX86.Prove.F10.FrMainC16.fm_names_dec (hdec1 _ (Array.getElem_mem_toList hk)) _ (ConLecheX86.Prove.F10.FrMainC16.fm_mem_of_keyH (hkey k hk))
  obtain ⟨Nk, hNk1⟩ := Option.isSome_iff_exists.1 hkn1
  have hNk3 : st3.decodeN (ConLecheX86.Prove.F10.FrMainC16.w1name d1 k) = some Nk := ConLecheX86.Link.decodeN_ext hle hNk1
  have hf1 : (ConLecheX86.Link.flagOf Nk).toNat % 32 = k + 1 := by
    rw [← fm_nflag_of hfl1 hNk1]; exact hchk k hk5
  rw [fm_nflag_of hfl3 hN, hkeys]
  constructor
  · intro hfN
    have hNN : N = Nk := ConLecheX86.Prove.F10.FrMainC16.fm_flag_unique (hfN.trans hf1.symm) (by omega) (by omega)
    subst hNN
    rw [ConLecheX86.Link.decodeN_inj hok3.wf hN hNk3]
  · intro he
    have he' : ConLecheX86.Prove.F10.FrMainC16.w1name d1 k = n := Option.some.inj he
    subst he'
    rw [hN] at hNk3
    cases hNk3
    exact hf1

end ConLecheX86.F2.Prove.F10.FrMainC16
