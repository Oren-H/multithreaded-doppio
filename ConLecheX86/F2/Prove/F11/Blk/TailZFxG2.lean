import ConLecheX86.F2.Prove.F11.Blk.TailZCg2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo mSort mElim mRecs ipOf)

namespace ZAfter

section Cg

variable {σ : Type} [IndCtx σ] {T : TierI}

/-- **The header after `ib_ctor_groups`**: word 0's high half is the entry count, every other field is as it
was. Each of the ten fields is its own rewrite, so a failure in one of them names itself. -/
theorem hdrN_cgHdr {a : IArgs T RbA} {hdr : List (BitVec 64)} {nc : Nat} (h : HdrN a hdr nc)
    (X : CGArgs σ) (hXhdr : X.hdr = hdr) (hXtot : X.total < 2 ^ 32) :
    HdrN a (cgHdr X) X.total := by
  have hlen : hdr.length = 9 := h.len
  have h0 : 0 < hdr.length := by omega
  have eno : ∀ j, j ≠ 0 → (cgHdr X).getD j 0#64 = hdr.getD j 0#64 := by
    intro j hj
    rw [cgHdr, hXhdr, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      ← List.getD_eq_getElem?_getD]
  have e0 : (cgHdr X).getD 0 0#64 = cgSetHi32 (hdr.getD 0 0#64) X.total := by
    simp [cgHdr, hXhdr, List.getD_eq_getElem?_getD, List.getElem?_set_self, h0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cgHdr, hXhdr, List.length_set, hlen]
  · simp only [lo32, e0, lo_cgSetHi32]
    exact h.k
  · simp only [hi32, e0]
    exact hi_cgSetHi32 _ _ hXtot
  · simpa only [lo32, eno 1 (by omega)] using h.nr
  · simpa only [hi32, eno 1 (by omega)] using h.np
  · simpa only [eno 5 (by omega)] using h.blk
  · simpa only [eno 6 (by omega)] using h.ms
  · simpa only [eno 7 (by omega)] using h.cs
  · simpa only [eno 8 (by omega)] using h.rs
  · simpa only [eno 4 (by omega)] using h.lps

/-- **The MS array after `ib_ctor_groups`**: only word `5 m + 2` of each entry changes, and `MsW` does not read
it. -/
theorem msUpTo_cgMs {a : IArgs T RbA} {mw : List (BitVec 64)} {m : Nat} (h : MsUpTo a mw m)
    (X : CGArgs σ) (hXms : X.ms = mw) :
    MsUpTo a (cgMs X) m := by
  refine ⟨?_, ?_⟩
  · rw [cgMs_length, hXms]; exact h.1
  · intro m' cv hm' hcv
    have hw := h.2 m' cv hm' hcv
    have e0 : (cgMs X).getD (5 * m') 0#64 = mw.getD (5 * m') 0#64 := by
      rw [cgMs_getD X (5 * m') (by omega), hXms]
    have e1 : (cgMs X).getD (5 * m' + 1) 0#64 = mw.getD (5 * m' + 1) 0#64 := by
      rw [cgMs_getD X (5 * m' + 1) (by omega), hXms]
    have e3 : (cgMs X).getD (5 * m' + 3) 0#64 = mw.getD (5 * m' + 3) 0#64 := by
      rw [cgMs_getD X (5 * m' + 3) (by omega), hXms]
    have e4 : (cgMs X).getD (5 * m' + 4) 0#64 = mw.getD (5 * m' + 4) 0#64 := by
      rw [cgMs_getD X (5 * m' + 4) (by omega), hXms]
    exact ⟨by simpa only [lo32, e0] using hw.name, by simpa only [hi32, e0] using hw.type,
      by simpa only [lo32, e1] using hw.dtype, by rw [e3]; exact hw.lps,
      by rw [e4]; exact hw.flags⟩

/-- `MS_NIDX` survives the same way: it is the high half of word `5 m + 1`. -/
theorem msNIdx_cgMs {a : IArgs T RbA} {mw : List (BitVec 64)} {ns : List Nat}
    (h : RbCut.MsNIdx a mw ns) (X : CGArgs σ) (hXms : X.ms = mw) :
    RbCut.MsNIdx a (cgMs X) ns := by
  intro m' hm'
  have e1 : (cgMs X).getD (5 * m' + 1) 0#64 = mw.getD (5 * m' + 1) 0#64 := by
    rw [cgMs_getD X (5 * m' + 1) (by omega), hXms]
  simpa only [hi32, e1] using h m' hm'

/-- `cgHdr` rewrites word 0 and nothing else. (`hdrN_cgHdr` proves this inline for its own ten fields; this is
the same step as a lemma, for a reader who wants one word.) -/
theorem cgHdr_getD_ne (X : CGArgs σ) (j : Nat) (hj : j ≠ 0) :
    (cgHdr X).getD j 0#64 = X.hdr.getD j 0#64 := by
  rw [cgHdr, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
    ← List.getD_eq_getElem?_getD]

/-- The high half of any header word but word 0 survives the call. -/
theorem hi32_cgHdr_ne (X : CGArgs σ) (j : Nat) (hj : j ≠ 0) : hi32 (cgHdr X) j = hi32 X.hdr j := by
  simp only [hi32, cgHdr_getD_ne X j hj]

theorem csOut_cw (X : CGArgs σ) {cw : List (BitVec 64)} (hcw : cw = cgCsWords X) :
    CSOut X = (X.csA ↦₆₄* cw) ∗
      memRegion (X.csA + BitVec.ofNat 64 (8 * cw.length)) (24 * X.nC - 8 * cw.length) := by
  subst hcw
  have hlen : (cgCsWords X).length = 3 * X.total := cgCsWords_length X
  have e1 : 8 * (cgCsWords X).length = 24 * X.total := by rw [hlen]; omega
  have e2 : 24 * X.nC - 24 * X.total = 24 * (X.nC - X.total) := by omega
  rw [CSOut, e1, e2]

end Cg

section Swap

variable [XHost] (T : TierI) (nd : Nat)

/-- **The ghost after `ib_ctor_groups`**, as one swap: the five fields the call changes go in with their facts,
the machine state does not change, and everything else is `hfx` verbatim. Stated without the call, so that it
needs no `IndCtx` instance; the three lemmas above turn the call's `cgHdr`/`cgMs` into the three facts. -/
theorem zFxGroups {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {hdr' mw' : List (BitVec 64)} {cs' : SepProp} {rt' : BitVec 64} {nc' : Nat}
    (hhdr : HdrN a hdr' nc') (hms : MsUpTo a mw' a.a.nT) (hnidx : RbCut.MsNIdx a mw' g.ns)
    (hrooms : IbRoomOK a.rb rt' a.rl) (hracc : IbRoomAcc a.S rt' a.rl)
    (hgrow : g.rt.toNat ≤ rt'.toNat) :
    TFx T nd a t s { g with hdr := hdr', mw := mw', cs := cs', rt := rt', nc := nc' } := by
  refine { hfx with hdr := hhdr, ms := hms, nidx := hnidx, rooms := hrooms, racc := hracc, rtle := ?_ }
  exact Nat.le_trans hfx.rtle hgrow

end Swap

section Names

variable {T : TierI}

theorem nm_names {a : IArgs T RbA} {nw : List (BitVec 32)} (h : NmUpTo a nw a.a.nT)
    (htlen : (cvTs a).length = a.a.nT) : nw.map BitVec.toNat = names a := by
  have hlen : nw.length = a.a.nT := h.1
  apply List.ext_getElem
  · simp only [names, List.length_map, hlen, htlen]
  · intro i hi1 hi2
    have hin : i < a.a.nT := by
      simpa only [List.length_map, hlen] using hi1
    have hiT : i < (cvTs a).length := by omega
    have hsome : (cvTs a)[i]? = some (cvTs a)[i] := List.getElem?_eq_getElem hiT
    have hval := h.2 i (cvTs a)[i] hin hsome
    have hnw : nw.getD i 0#32 = nw[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hnw] at hval
    simpa only [names, List.getElem_map] using hval

end Names

end ZAfter

end ConLecheX86.F2.Prove.F11.Blk.RbTail
