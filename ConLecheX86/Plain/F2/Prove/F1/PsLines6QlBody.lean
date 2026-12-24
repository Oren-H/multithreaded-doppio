import ConLecheX86.Plain.F2.Prove.F1.PsLines6KlBody
import ConLecheX86.Plain.F2.Prove.F1.PsLines4On

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off in_bytes Win win_cmp win_prefix win_lend win_app' bytesU_take_length nlf_bytesU lamPre rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 8000000 in
/-- **`ps_plain__ql_body`**: the last fixed word, the body, the name's field and its number in the table. -/
theorem ql_body {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (lw : BitVec 32) (lv : BitVec 64)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) :
    (Qlcuts LG room dc x R ra t lw lv j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.body g bi) := by
  xenter hk
  obtain ⟨h0, hOwn, hws, hdx⟩ : LpStW kLamW LG room dc x t 9 j p q g s ∧ KOwn x j 9 p ∧ (∀ w ∈ (lamWs bi).dropLast, win x.L (off x.ls j + (6 + 9) + w.1) = w.2) ∧
        s.regs.rdx.toBitVec = lpAt x j ((6 + 9) + ((biText bi).length + 31)) := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, hstk, -, -⟩ := h0.core
  have hle := hok.1.ex.le
  have hKT := hA.2.1
  have hKM := hA.2.2.1
  have hKN := hA.2.2.2
  rw [← h14] at hKT hKM hKN
  have h10 := h0.r10n (by omega) (by omega)
  have hbl := Kl.biText_len bi
  have hsI := hOwn.text hOwn.le (by omega)
  have hlI := bytesU_take_length hOwn.le
  have hwK := win_app' h0.win (win_lend hOwn.le) rfl
  generalize hI : bytesU ((x.L.drop (off x.ls j + 6)).take 9) = sI at hsI hlI hwK
  have h6l : kLamW.length = 6 := rfl
  have hKl : (kLamW ++ sI).length = 6 + 9 := by rw [List.length_append, hlI, h6l]
  have hrmK := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by simp only [List.mem_append, not_or]; exact ⟨by decide, hsI.1⟩) hwK) (show 64 ≤ 64 by omega)
  rw [hKl] at hrmK
  obtain ⟨B, hB⟩ : ∃ B, B = (6 + 9) + ((biText bi).length + 31) := ⟨_, rfl⟩
  rw [← hB] at hdx
  have rd := fun (a : Nat) (w : Width) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : off x.ls j + a + w.bytes ≤ x.L.length) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec lw lv ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
      (off x.ls j + a) w (by simp only [LoopMem]; xent) (by omega) ha
  have rk := fun (a m : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : off x.ls j + a + m ≤ x.L.length) =>
    rd_at_off (n := m) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  have kw := fun (o : Nat) (c : BitVec 64) h => kt_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec)
    (w := lw) (v := lv) (S := s.regs.r14.toBitVec) (congrArg _ h14) o c h
  have a1 : s.regs.rdx.toBitVec - 8#64 = lpAt x j (B - 8) := by
    rw [hdx]; simp only [lpAt]
    rw [show off x.ls j + B = (off x.ls j + (B - 8)) + 8 by omega, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (off x.ls j + (B - 8)) = z; bv_omega
  have r1 := rd (B - 8) .W64 _ a1 (by simp only [Width.bytes]; omega)
  have k1 := rk (B - 8) 8 _ a1 (by omega)
  xstep 2
  clear r1 k1
  have m2 := kw 2425288 4189044075680375340#64 (by decide)
  have u2 := kt_ok hKT 2425288
  xstep 1
  clear m2 u2
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz1
  have hall : ∀ w ∈ lamWs bi, win x.L (off x.ls j + 6 + sI.length + w.1) = w.2 := by
    intro w hw
    rw [Kl.lamWs_last, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · rw [hlI, show off x.ls j + 6 + 9 + w.1 = off x.ls j + (6 + 9) + w.1 by omega]; exact hws w hw
    · show win x.L (off x.ls j + 6 + sI.length + ((biText bi).length + 23)) = _
      rw [hlI, show off x.ls j + 6 + 9 + ((biText bi).length + 23) = off x.ls j + (B - 8) by omega]; exact hz1
  have hwF := lam_fixed (bi := bi) hwK (by rw [hlI]; omega) hall
  have hHd : HdLam p (lamPre sI bi) bi := ⟨sI, rfl, hsI⟩
  have hnF : (10 : UInt8) ∉ lamPre sI bi ++ kBody.drop 1 := by
    simp only [lamPre, List.mem_append, not_or]
    exact ⟨⟨⟨⟨⟨by decide, hsI.1⟩, by decide⟩, by cases bi <;> decide⟩, by decide⟩, by decide⟩
  have hFl : (lamPre sI bi ++ kBody.drop 1).length = B := by
    simp only [lamPre, List.length_append, hlI, show kLam0.length = 6 from rfl, show kLam1.length = 22 from rfl, show (kBody.drop 1).length = 8 from rfl, List.length_cons, List.length_nil]
    omega
  have hFl1 : (lamPre sI bi).length = B - 8 := by
    rw [List.length_append, show (kBody.drop 1).length = 8 from rfl] at hFl; omega
  have hrmF := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnF hwF) (show 64 ≤ 64 by omega)
  rw [hFl] at hrmF
  have hwD := win_drop2 hwF
  rw [hFl1] at hwD
  have a3 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec = lpAt x j (B + 9 - 8) := by
    rw [h10, Kl.back8 s.regs.rdx.toBitVec (BitVec.ofNat 64 9)]
    exact (lpAt_add (c := 9) a1).trans (lpAt_eq (by omega))
  have r3 := rd (B + 9 - 8) .W64 _ a3 (by simp only [Width.bytes]; omega)
  have k3 := rk (B + 9 - 8) 8 _ a3 (by omega)
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz2
  clear r3 k3
  have hcol : x.L[off x.ls j + B - 1]'(by omega) = 0x3A#8 := by
    have h := win_byte (i := 7) hwD (by decide) (by omega)
    simp only [show off x.ls j + (B - 8) + 7 = off x.ls j + B - 1 by omega] at h
    exact h
  obtain ⟨d1, hie1, hfb⟩ := h0.last.2 rfl
  have rF := rd B .W8 _ hdx (by simp only [Width.bytes]; omega)
  have kF := rk B 1 _ hdx (by omega)
  xstep 1
  clear rF kF
  have m15 := lp_first (dc := dc) (x := x) (R := LpWords t.regs.r14.toBitVec lw lv ∗ (KtCells t.regs.r14.toBitVec ∗ R)) (ra := ra) (t := t) (q := qSt q c0 t0) (g := g)
    (r := s.regs.rsp.toBitVec) hie1
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  xstep 1
  clear m15
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hzF
  have hNB := (h0.last.1.hit (by omega) (Nat.le_refl 9) (o := off x.ls j + B) (by omega) (by omega) hcol (by
    rw [show off x.ls j + B + 9 - 8 = off x.ls j + (B + 9 - 8) by omega]; exact hz2) (fun _ => by
    rw [byte_of_w8 (by omega) hzF]; exact hfb)).numAtPlain
  clear hzF hie1 hfb hsr hsw
  have hsB := hNB.text hNB.le (by omega)
  have hlB := bytesU_take_length hNB.le
  have hwP := win_app' hwF (win_lend hNB.le) (by rw [hFl])
  generalize hBB : bytesU ((x.L.drop (off x.ls j + B)).take 9) = sB at hsB hlB hwP
  have hBody : BodyOK (HdLam p) (lamPre sI bi ++ kBody.drop 1 ++ sB) bi (p.exprs.size - 1) := ⟨_, sB, hHd, rfl, hsB⟩
  have hPl : (lamPre sI bi ++ kBody.drop 1 ++ sB).length = B + 9 := by rw [List.length_append, hFl, hlB]
  have hnP : (10 : UInt8) ∉ lamPre sI bi ++ kBody.drop 1 ++ sB := by rw [List.mem_append, not_or]; exact ⟨hnF, hsB.1⟩
  generalize hPP : lamPre sI bi ++ kBody.drop 1 ++ sB = P1 at hwP hBody hPl hnP
  have hrmP := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnP hwP) (show 64 ≤ 64 by omega)
  rw [hPl] at hrmP
  xstep 1
  rw [BitVec.add_comm] at a3
  generalize s.regs.r10.toBitVec + s.regs.rdx.toBitVec = rdx at a3 ⊢
  have a5 : rdx + 8#64 = lpAt x j (B + 9) := (lpAt_add (c := 8) a3).trans (lpAt_eq (by omega))
  have r5 := rd (B + 9) .W64 _ a5 (by simp only [Width.bytes]; omega)
  have k5 := rk (B + 9) 8 _ a5 (by omega)
  xstep 1
  clear r5 k5
  have m6 := kw 2425296 4189022123868430892#64 (by decide)
  have u6 := kt_ok hKT 2425296
  xstep 1
  clear m6 u6
  xstep 1
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i hz3
  have hwN : Win (bytesU x.L) (off x.ls j + (B + 9)) kName := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hz3 (by decide)
  have hwPN := win_app' hwP hwN (by rw [hPl])
  have hQl : (P1 ++ kName).length = B + 9 + 8 := by rw [List.length_append, hPl]; rfl
  have hNm : KNm (HdLam p) bi p (P1 ++ kName) := ⟨P1, hBody, rfl⟩
  have hnQ : (10 : UInt8) ∉ P1 ++ kName := by rw [List.mem_append, not_or]; exact ⟨hnP, by decide⟩
  generalize P1 ++ kName = P at hwPN hQl hNm hnQ
  have a7 : rdx + 16#64 = lpAt x j P.length := (lpAt_add (c := 16) a3).trans (lpAt_eq (by omega))
  have hAt : ∀ s' : MachineData, s'.regs.rdx.toBitVec = rdx → KAt x j P 16 s' := fun s' e => ⟨hwPN, hnQ, by rw [e]; exact a7⟩
  have r7 := rd P.length .W64 _ a7 (by simp only [Width.bytes]; omega)
  have k7 := rk P.length 8 _ a7 (by omega)
  xstep 1
  clear r7 k7
  have m8 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec lw lv ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g
      s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + 2425560#64) .W64 cMul :=
    MemRd.of_pts64 (by simp only [LoopMem, KtCells]; rw [h14]; xent)
  have u8 := RdOK.of_wr hKM
  xstep 3
  clear m8 u8
  have hs' : ((cMul * win x.L (off x.ls j + P.length)) >>> 52).toNat = slot 12 (win x.L (off x.ls j + P.length)) := slot12 _
  have hsl : slot 12 (win x.L (off x.ls j + P.length)) < 4096 := slot_lt (k := 12) (by decide) _
  change ((11400714819323198485#64 * win x.L (off x.ls j + P.length)) >>> 52).toNat = _ at hs'
  generalize hcv : (11400714819323198485#64 * win x.L (off x.ls j + P.length)) >>> 52 = c at hs' ⊢
  have hcl : c.toNat < 4096 := by rw [hs']; exact hsl
  have hcn : c = BitVec.ofNat 64 (slot 12 (win x.L (off x.ls j + P.length))) := by rw [← hs']; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  refine Kl.wpS_kt (S := t.regs.r14.toBitVec) fun ks ns hT => ?_
  have b1 : c.toNat < ks.length := by rw [hT.1.lk]; exact hcl
  have b2 : c.toNat < ns.length := by rw [hT.1.ln]; exact hcl
  have m9 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec lw lv ∗ (Kl.KtTab t.regs.r14.toBitVec ks ns ∗ R)) ra t (qSt q c0 t0) g
      s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + c * 8#64 + 2428928#64) .W64 (ks.getD c.toNat 0#64) :=
    Kl.kn_key_rd (by simp only [LoopMem, Kl.KtTab]; rw [h14]; xent) b1
  have u9 : X86WP.RdOK (s.regs.r14.toBitVec + c * 8#64 + 2428928#64) 8 := RdOK.of_wr (Kl.kn_key_ok hKN hcl)
  xstep 2
  ·
    xcut (.nmiss g bi P)
    · exact ⟨h0.same, hNm, hAt _ rfl, rfl, hcn⟩
    · exact Kl.loopMem_close hT hm
  rename_i hkey
  clear m9 u9
  have m10 : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec lw lv ∗ (Kl.KtTab t.regs.r14.toBitVec ks ns ∗ R)) ra t (qSt q c0 t0) g
      s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + c * 4#64 + 2461696#64) .W32 (ns.getD c.toNat 0#32) :=
    Kl.kn_len_rd (by simp only [LoopMem, Kl.KtTab]; rw [h14]; xent) b2 hcl
  have u10 : X86WP.RdOK (s.regs.r14.toBitVec + c * 4#64 + 2461696#64) 4 := RdOK.of_wr (Kl.kn_len_ok hKN hcl)
  have hk1 : ks[slot 12 (win x.L (off x.ls j + P.length))]? = some (win x.L (off x.ls j + P.length)) := by
    rw [← hs', List.getElem?_eq_getElem b1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b1, Option.getD_some] at hkey
    exact congrArg some hkey.symm
  have hk2 : ns[slot 12 (win x.L (off x.ls j + P.length))]? = some (ns.getD c.toNat 0#32) := by
    rw [← hs', List.getElem?_eq_getElem b2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b2, Option.getD_some]
  obtain ⟨d, v2, hd7, hlen, hNv⟩ := (hT.1.look hT.2 hk1 hk2).at (by omega)
  xrun hk stops ["ps_plain__ql_name"]
  xcut (.name g bi P d v2)
  · refine ⟨h0.same, hNm, hAt _ rfl, hNv.pos, hd7, hNv, ?_⟩
    show BitVec.setWidth 64 (ns.getD c.toNat 0#32) = _
    rw [hlen]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · exact Kl.loopMem_close hT hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
