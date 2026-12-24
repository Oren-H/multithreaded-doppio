import ConLecheX86.Prove.F1.IndLRec
import ConLecheX86.Prove.F1.IndApart
import ConLecheX86.Prove.F1.PaIndResC

open Kraken.X64

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaIndArgs

open ConLecheX86.Prove.F1

/-- A word of LREC's first eight. -/
theorem tk {LR : List (BitVec 64)} {j : Nat} (h : j < 8) : (LR.take 8).getD j 0#64 = LR.getD j 0#64 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A count word standing for `n`. -/
theorem cnt_eq {w : BitVec 64} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt w.isLt]

/-- `pa_ind_res`'s list fields as `IndApart`'s. -/
def toF : PaIndRes.LS → IndField
  | .tA i => .tA i
  | .tC i => .tC i
  | .tL i => .tL i
  | .cL c => .cL c
  | .rA r => .rA r
  | .rL r => .rL r

theorem toF_inj {s s' : PaIndRes.LS} (h : toF s = toF s') : s = s' := by
  cases s <;> cases s' <;> simp_all [toF]

/-- **The layout from the apartness** (the same windows, field by field). -/
theorem layout_of_apart {x : PaIndRes.Args}
    (h : IndApart x.IW x.lb x.rb x.o x.oc x.or x.tys.length x.cts.length x.rcs.length) : PaIndRes.Layout x where
  tc := h.tc
  tr := h.tr
  cr := h.cr
  lists s s' hs hs' hne j h1 h2 :=
    h.lists (toF s) (toF s') (by cases s <;> exact hs) (by cases s' <;> exact hs') (fun e => hne (toF_inj e)) j
      (by cases s <;> exact h1) (by cases s' <;> exact h2)
  rules := h.rules

/-- **`pa_ind_res`'s arguments from the reader's post.** LREC's twelve words whose first eight stand for the
inductive record `.ind ts cs rs` in the reader's cells `c`, the blocks and lists apart, the areas inside the address
space, LISTBUF below `2 ^ 32` words, the maps: `PaIndRes.ArgsOK` at INDBUF, LISTBUF, RULEBUF of `c`, for the TYPE,
CTOR and REC block offsets the LREC words give. -/
theorem args_of_lrec {p : PState} {m : IdImg} {ren : RenMap} {LR : List (BitVec 64)} {c : Obj.Cells} {ts : List IndTypeRec}
    {cs : List IndCtorRec} {rs : List IndRecRec}
    (hLR : LR.length = 12) (hL : Obj.IndLRec (LR.take 8) c (.ind ts cs rs))
    (hA : ∀ ot oc oR, Obj.ListIn c.IA.b c.IA.n 20 (LR.getD 2 0#64) (LR.getD 3 0#64) ot →
      Obj.ListIn c.IA.b c.IA.n 10 (LR.getD 4 0#64) (LR.getD 5 0#64) oc →
      Obj.ListIn c.IA.b c.IA.n 15 (LR.getD 6 0#64) (LR.getD 7 0#64) oR →
      IndApart c.IA.W c.LA.b c.RA.b ot oc oR ts.length cs.length rs.length)
    (hIA : c.IA.OK) (hLA : c.LA.OK) (hRA : c.RA.OK) (hLW : c.LA.W.length < 2 ^ 32)
    (hnm : Look p.names ren.names.word m.nm.cells m.cap) (hex : Look p.exprs ren.exprs.word m.ex.cells m.cap) (hcap : m.cap ≤ 2 ^ 32) :
    ∃ o oc oR, PaIndRes.ArgsOK
      ⟨p, m, LR, c.IA.b, c.IA.W, o, oc, oR, c.LA.b, c.LA.W, c.RA.b, c.RA.W, ts, cs, rs, ren⟩ := by
  obtain ⟨ts', cs', rs', heq, _, _, _, ⟨ot, hTl, hTn, hT⟩, ⟨oc, hCl, hCn, hC⟩, ⟨oR, hRl, hRn, hR⟩⟩ := hL
  cases heq
  rw [tk (j := 2) (by decide), tk (j := 3) (by decide)] at hTl
  rw [tk (j := 4) (by decide), tk (j := 5) (by decide)] at hCl
  rw [tk (j := 6) (by decide), tk (j := 7) (by decide)] at hRl
  simp only [wn, tk (j := 3) (by decide : 3 < 8), tk (j := 5) (by decide : 5 < 8),
    tk (j := 7) (by decide : 7 < 8)] at hTn hCn hRn
  have hA' := hA ot oc oR hTl hCl hRl
  obtain ⟨hTp, hTb⟩ := hTl
  obtain ⟨hCp, hCb⟩ := hCl
  obtain ⟨hRp, hRb⟩ := hRl
  rw [hTn] at hTb
  rw [hCn] at hCb
  rw [hRn] at hRb
  have hI1 := hIA.1
  have hI2 := hIA.2
  have hR1 := hRA.1
  have hR2 := hRA.2
  refine ⟨ot, oc, oR, hLR, hTp, cnt_eq hTn, hCp, cnt_eq hCn, hRp, cnt_eq hRn,
    ⟨by show ot + 20 * ts.length ≤ c.IA.W.length; omega, fun i hi => (hT i hi).1⟩,
    ⟨by show oc + 10 * cs.length ≤ c.IA.W.length; omega, fun i hi => (hC i hi).1⟩,
    ⟨by show oR + 15 * rs.length ≤ c.IA.W.length; omega, fun i hi => (hR i hi).1⟩,
    fun r hr => ?_, layout_of_apart hA', hnm, hex, hcap,
    by show 8 * c.IA.W.length < 2 ^ 64; omega, hLW, by show 8 * c.RA.W.length < 2 ^ 64; omega⟩
  obtain ⟨_, _, _, orr, ⟨hp, hb⟩, hn, hu⟩ := hR r hr
  simp only [wn] at hn
  rw [hn] at hb
  refine ⟨hn, orr, hp, by show orr + 4 * rs[r].rules.length ≤ c.RA.W.length; omega, fun u hu' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hu u hu'
  exact ⟨congrArg some h1.symm, h2, congrArg some h3.symm⟩

end ConLecheX86.Prove.F1.PaIndArgs
