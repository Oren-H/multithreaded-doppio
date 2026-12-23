import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.PinsC16.OpSpec
import ConLecheX86.Prove.PinsC16.SArr
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.OpSpec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Repair3
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.PinsC16.DumpLemmas
import ConLecheX86.F2.Roots.Prove.PinsC16.DumpLemmas
import ConLecheX86.F2.Roots.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Prove.PinsC16.InternC2Facts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Dump
open_if_ns ConLecheX86.Prove.PinsC16.Dump
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive DumpAcc DumpArgs DumpCells DumpCellsV DumpG DumpKeep DumpOK EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes OpArgs OpRes PinTabs PinTabsAcc ReadsOp StoreEnvOK TabDec VarArgs VarRes dumpCells_env envOK_of_dump envOf opBlock pnBlobC pnDumpC pnEntryC pnIdnameC pnOpC pnVariantC pnVariantEC pnVariantEC_meets_pnVariantC
open_if_ns ConLecheX86.F2.Prove.Pins

/-- An intern keeps `LitResOK` (at `internC2`). -/
theorem litResOK_of_intern {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.internC2 v = some (h, st')) : LitResOK st' lr := by
  obtain ⟨-, hn, hs⟩ := intern_declC2 hi
  unfold LitResOK at hl ⊢
  rw [hn, hs]
  exact hl

/-- An intern keeps `DeclLive` (the declaration words stay, the top grows; at `internC2`). -/
theorem declLive_of_intern {st st' : Store} {v : Node} {h : Handle} (hl : ConLecheX86.Prove.PinsC16.DeclLive st)
    (hwf : st.WF) (hi : st.internC2 v = some (h, st')) : ConLecheX86.Prove.PinsC16.DeclLive st' :=
  ConLecheX86.Prove.PinsC16.Dump.declLive_of_ext hl (intern_declC2 hi).1 (intern_extC2 hwf hi).top

/-- The image of the same store grows: the declaration words stand. -/
theorem declWordOK_of_grow {st : Store} {img img' : StoreImg2} (hd : DeclWordOK2 st img.us)
    (hok : StoreImgOK2 st img) (hgr : Grow2 img img') : DeclWordOK2 st img'.us :=
  ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_grow hd hok hgr

/-- An intern of a node that is no name keeps the declaration words (at `internC2`: found, found as a chunk (`hitSt`), or
added at `placeU st.top v`). -/
theorem declWordOK_of_intern {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hd : DeclWordOK2 st img.us) (hok : StoreImgOK2 st img) (hi : st.internC2 v = some (h, st'))
    (hgr : Grow2 img img') (hv : ∀ p, v ≠ .n p) : DeclWordOK2 st' img'.us := by
  have hwf := hok.wf
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact declWordOK_of_grow hd hok hgr
  · intro g hg
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hg
    exact declWordOK_of_grow hd hok hgr g (by rw [ConLecheX86.F2.Prove.PinsC16.decodeN_of_hitSt hn]; rfl)
  · intro g hg
    by_cases hgt : g = placeU st.top v
    · subst hgt
      obtain ⟨p, hp⟩ := decodeN_top_name hg
      exact absurd hp (hv p)
    · have hg0 := decodeN_old hwf hgt hg
      obtain ⟨w, hw⟩ := ConLecheX86.Prove.PinsC16.viewN_of_decodeN hg0
      have hlt := ConLecheX86.F2.Prove.PinsC16.name_unit_lt_top2 hok.wf2
        (ConLecheX86.Prove.PinsC16.node_of_viewN hw)
      have htop := hok.top
      rw [ConLecheX86.Prove.Store.u64At_congr (fun m hm => hgr.old m (by
        (try simp only [ConLecheX86.Model.Handle] at *); omega))]
      exact hd g hg0

/-- The bytes the dump reader holds: the slice, the sentinel LF, the pad. -/
abbrev Bx (x : DumpArgs) : List (BitVec 8) := x.D ++ 0x0A#8 :: x.pad

/-- `pn_lit`'s fact, on the reader's bytes. -/
theorem pre_bx (x : DumpArgs) {T : List (BitVec 8)} {c : Nat} (h : T <+: x.D.drop c) (hc : c ≤ x.D.length) :
    ((Bx x).drop c).take T.length = T ∧ c + T.length ≤ x.D.length := by
  obtain ⟨r, hr⟩ := h
  have hl := congrArg List.length hr
  simp only [List.length_append, List.length_drop] at hl
  refine ⟨?_, by omega⟩
  simp only [Bx]
  rw [List.drop_append_of_le_length hc, ← hr, List.append_assoc, List.take_left]

/-! ### The header's toolchain -/

/-! ### The reader's bytes -/

theorem bx_length (x : DumpArgs) : (Bx x).length = x.D.length + 1 + x.pad.length := by
  simp only [Bx, List.length_append, List.length_cons]; omega

/-- The slice from the cursor `c` on, without the sentinel: what `pn_lit` checks against. -/
theorem bx_window (x : DumpArgs) {c : Nat} (hc : c ≤ x.D.length) :
    ((Bx x).drop c).take (x.D.length - c) = x.D.drop c := by
  simp only [Bx]
  rw [List.drop_append_of_le_length hc, List.take_append_of_le_length (by simp)]
  exact List.take_of_length_le (by simp)

theorem bx_lf (x : DumpArgs) : (Bx x)[x.D.length]? = some 0x0A#8 := by
  simp [Bx]

/-- From the cursor `c` (not past the slice): the line invariant of the line readers. -/
theorem lineInv_bx (x : DumpArgs) {c : Nat} (hc : c ≤ x.D.length) (hpad : x.pad.length = 15)
    (hfit : x.D.length + 16 < 2 ^ 64) : F1.LineInv ((Bx x).drop c) := by
  refine ⟨⟨x.D.length - c, ?_, ?_⟩, ?_⟩
  · rw [List.getElem?_drop, show c + (x.D.length - c) = x.D.length by omega]; exact bx_lf x
  · rw [List.length_drop, bx_length]; omega
  · rw [List.length_drop, bx_length]; omega

/-- From the cursor `c`: the slice end of the line readers (`pn_op`). -/
theorem endInv_bx (x : DumpArgs) {c : Nat} (hc : c ≤ x.D.length) (hpad : x.pad.length = 15)
    (hfit : x.D.length + 16 < 2 ^ 64) : EndInv ((Bx x).drop c) (x.D.length - c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_drop, bx_length]; omega
  · rw [List.getElem?_drop, show c + (x.D.length - c) = x.D.length by omega]; exact bx_lf x
  · rw [List.length_drop, bx_length]; omega

/-! ### UTF-8 bytes -/

/-! ## 3. The record and M6's `setH` -/

theorem opH_op {anonH lzH : Handle} {o : POp} {st st' : Store} {oh : OpH}
    (h : opHMkF2 anonH lzH o st = some (oh, st')) : oh.op = o.op := by
  unfold opHMkF2 at h
  simp only [bind, StateT.bind, Option.bind_eq_bind] at h
  obtain ⟨⟨_, st1⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, st2⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, st3⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, st4⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]

/-- **`setH` on the dump read**: the toolchain interned first, then the op objects in the file's order. -/
theorem setH_eq {anonH lzH : Handle} {tc : String} {os : List POp} {st st1 st' : Store} {hT : Handle}
    {hs : List OpH} (ht : st.internSC2 tc = some (hT, st1)) (hm : os.mapM (opHMkF2 anonH lzH) st1 = some (hs, st'))
    (hl : hs.length = 11) (hop : ∀ i, i < 11 → (hs.getD i default).op = opNameAt.getD i "") :
    setHMkF2 anonH lzH ⟨tc, os⟩ st =
      some (⟨hT, (ConLecheX86.Prove.PinsC16.Dump.selOf hs).map (·.pin), (ConLecheX86.Prove.PinsC16.Dump.selOf hs).map (·.proofs), (ConLecheX86.Prove.PinsC16.Dump.selOf hs).map (·.typePins)⟩, st') := by
  unfold setHMkF2
  simp only [bind, StateT.bind, Option.bind_eq_bind, lift, ht, Option.bind_some, hm, ConLecheX86.Prove.PinsC16.Dump.sel_eq hl hop, need]
  rfl

variable [XHost]

/-- **A T_GEN maker of a node that is no name and no bvar**: the
post's facts lifted to the whole image `⟨img', g', w.bv⟩`. -/
theorem whole_of_gen {st st' : Store} {w : WholeImg2} {img' : StoreImg2} {g' : GenImg} {anonH lzH : Handle}
    {e : Env} {B S : BitVec 64} {v : Node} {h : Handle} (hok : StoreOK st w anonH lzH) (henv : StoreEnvOK st w e)
    (hacc : WholeAcc2 B S w) (hbv : ∀ i, v ≠ .e (.bvar i)) (hn : ∀ p, v ≠ .n p)
    (hi : st.internC2 v = some (h, st')) (hok' : StoreImgOK2 st' img') (hg' : GenOKx st' g')
    (hp' : PayloadOK2 st' img'.us) (hgr : Grow2 w.img img') (hb : g'.base = w.g.base) (hlg : g'.lg = w.g.lg) :
    StoreOK st' ⟨img', g', w.bv⟩ anonH lzH ∧ StoreEnvOK st' ⟨img', g', w.bv⟩ e ∧ WGrow2 w ⟨img', g', w.bv⟩ ∧
      WholeAcc2 B S ⟨img', g', w.bv⟩ := by
  have hwf := hok.1.wf
  have hX := intern_extC2 hwf hi
  have hga : GenAcc g' := by
    unfold GenAcc GenImg.n
    rw [hb, hlg]
    exact hacc.2.1
  exact ⟨⟨⟨hok', hg', hp', ConLecheX86.F2.Prove.PinsC16.bvarOK_of_internC2 hwf hok.1.bv hbv hi⟩, hok.2.ext hX⟩,
    ⟨litResOK_of_intern henv.1 hi, declWordOK_of_intern henv.2.1 hok.1.img hi hgr hn,
      declLive_of_intern henv.2.2 hwf hi⟩,
    hgr, ⟨hacc.1.of_grow hgr, hga, hacc.2.2⟩⟩

end ConLecheX86.F2.Prove.PinsC16.Dump
