import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.Prove.F11.Drv.CheckBlockShape
import ConLecheX86.Prove.F11.Blk.GlueCbG
import ConLecheX86.Prove.F11.Blk.TailZShape

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

namespace Part288

/-! ## The two spellings of a 32-bit field -/

/-- **A word carrying a pair of u32 fields**, as BLOCK's rule words do (`ctor | nfields << 32`): both halves
read back. The bound on the high half is free — the word is 64 bits wide. -/
theorem fld_of_pair {w : BitVec 64} {c n : Nat} (h : w.toNat = c + 2 ^ 32 * n) (hc : c < 2 ^ 32) :
    Store.fld w 0 32 = c ∧ Store.fld w 32 32 = n := by
  have hlt : w.toNat < 2 ^ 64 := w.isLt
  constructor <;> simp only [Store.fld, Nat.pow_zero, Nat.div_one] <;> omega

/-- **A word carrying one u32 field in its low half**, when the whole word is that number. -/
theorem fld_of_val {w : BitVec 64} {v : Nat} (h : w.toNat = v) (hv : v < 2 ^ 32) :
    Store.fld w 0 32 = v := by
  simp only [Store.fld, Nat.pow_zero, Nat.div_one]
  omega

/-- A word of a 48-byte entry is that word of the whole array. -/
theorem getD_sub (l : List (BitVec 64)) (n m k : Nat) (hk : k < m) :
    ((l.drop n).take m).getD k 0#64 = l.getD (n + k) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop]

/-! ## The RS entry of one recursor, as both readers see it -/

/-! ## The step itself -/

/-- **One recursor's two RS records, read off the RS array alone** (no coherence). See the section note for the
two premises `hbw` carries and where they land. -/
theorem rs_entry_block {R : RO} {b : Blk} {p : BlockShape} {hdr rw : List (BitVec 64)}
    (hrwIn : InRO R (shRecs hdr) rw) (hrsf : RsFields b p rw) (htgt : RsTgt p rw)
    (hbw : ∀ j (hj : j < p.recs.length), ∃ l : Nat,
      rw.getD (6 * j + 4) 0#64 = b.bb + BitVec.ofNat 64 (8 * l) ∧
      l + 2 * (p.recs[j]).rules.length ≤ b.bw.length ∧
      (∀ i (hi : i < (p.recs[j]).rules.length), ((p.recs[j]).rules[i]).rhs < 2 ^ 32) ∧
      ConLecheX86.Prove.F1.Decl.RulesAt b.bw l (p.recs[j]).rules)
    (j : Nat) (hj : j < p.recs.length) :
    Tbl.RsFire R (shRecs hdr + BitVec.ofNat 64 (48 * j)) p.recs[j] ∧
      RsInst b R (shRecs hdr + BitVec.ofNat 64 (48 * j)) p.recs[j] := by
  have hfit : 6 * j + 6 ≤ rw.length := by rw [hrsf.1]; omega
  have hsub : InRO R (shRecs hdr + BitVec.ofNat 64 (48 * j)) ((rw.drop (6 * j)).take 6) := by
    have h8 : 8 * (6 * j) = 48 * j := by omega
    have := Drv.CheckBlock.InRO.sub hrwIn (6 * j) 6 hfit
    rwa [h8] at this
  have hlen6 : ((rw.drop (6 * j)).take 6).length = rsWords := by
    show _ = 6
    rw [List.length_take, List.length_drop]; omega
  have hword : ∀ k, k < 6 → ((rw.drop (6 * j)).take 6).getD k 0#64 = rw.getD (6 * j + k) 0#64 :=
    fun k hk => getD_sub rw (6 * j) 6 k hk
  have hlo : ∀ k, k < 6 → lo32 ((rw.drop (6 * j)).take 6) k = lo32 rw (6 * j + k) := by
    intro k hk
    show BitVec.setWidth 32 _ = BitVec.setWidth 32 _
    rw [hword k hk]
  have hhi : ∀ k, k < 6 → hi32 ((rw.drop (6 * j)).take 6) k = hi32 rw (6 * j + k) := by
    intro k hk
    unfold hi32
    rw [hword k hk]
  have hf : RsField b rw j p.recs[j] := hrsf.2 j hj
  have htype : RsType p.recs[j] ((rw.drop (6 * j)).take 6) := by
    show (hi32 _ 0).toNat = _
    rw [hhi 0 (by omega)]; exact hf.type
  have hmi : RsMI p.recs[j] ((rw.drop (6 * j)).take 6) := by
    show (lo32 _ 1).toNat = _
    rw [hlo 1 (by omega)]; exact hf.mI
  have hrp : RsRP p.recs[j] ((rw.drop (6 * j)).take 6) := by
    show (hi32 _ 1).toNat = _
    rw [hhi 1 (by omega)]; exact hf.rP
  refine ⟨⟨_, hsub, hlen6, htype, hmi, hrp, ?_⟩,
    ⟨_, hsub, hlen6, ?_, ?_, htype, ?_, ?_, ?_, hmi, hrp, hf.mI_lt, hf.rP_lt⟩⟩
  ·
    show (lo32 _ 2).toNat = _
    rw [hlo 2 (by omega)]; exact htgt.2 j hj
  ·
    show (lo32 _ 5).toNat = _
    have hk32 : (p.recs[j]).isK.toNat < 2 ^ 32 := by cases (p.recs[j]).isK <;> decide
    show (BitVec.setWidth 32 (((rw.drop (6 * j)).take 6).getD 5 0#64)).toNat = _
    rw [BitVec.toNat_setWidth, hword 5 (by omega), hf.isK]
    omega
  ·
    show (lo32 _ 0).toNat = _
    rw [hlo 0 (by omega)]; exact hf.name
  ·
    refine Or.inl ?_
    rw [hword 3 (by omega)]
    exact hf.lps
  ·
    show (hi32 _ 2).toNat = _
    rw [hhi 2 (by omega)]; exact hf.nrules
  ·
    intro _
    obtain ⟨l, haddr, hb2, hrhs, hra⟩ := hbw j hj
    have hwslen : ((b.bw.drop l).take (2 * (p.recs[j]).rules.length)).length =
        2 * (p.recs[j]).rules.length := by
      rw [List.length_take, List.length_drop]; omega
    refine ⟨(b.bw.drop l).take (2 * (p.recs[j]).rules.length), Or.inl ⟨l, ?_, ?_, ?_⟩, hwslen,
      fun i hi => ?_⟩
    · show rsRules _ = _
      rw [show rsRules ((rw.drop (6 * j)).take 6) = ((rw.drop (6 * j)).take 6).getD 4 0#64 from rfl,
        hword 4 (by omega)]
      exact haddr
    · rw [hwslen]; omega
    · rw [hwslen]
    · obtain ⟨hg1, hg2, hg3⟩ := ConLecheX86.Prove.F11.Blk.RbTail.rulesAt_get hra i hi
      have he0 : ((b.bw.drop l).take (2 * (p.recs[j]).rules.length)).getD (2 * i) 0#64 =
          b.bw.getD (l + 2 * i) 0#64 :=
        getD_sub b.bw l (2 * (p.recs[j]).rules.length) (2 * i) (by omega)
      have he1 : ((b.bw.drop l).take (2 * (p.recs[j]).rules.length)).getD (2 * i + 1) 0#64 =
          b.bw.getD (l + 2 * i + 1) 0#64 := by
        have := getD_sub b.bw l (2 * (p.recs[j]).rules.length) (2 * i + 1) (by omega)
        rwa [show l + (2 * i + 1) = l + 2 * i + 1 from by omega] at this
      rw [he0, he1]
      exact ⟨(fld_of_pair hg1 hg2).1, (fld_of_pair hg1 hg2).2, fld_of_val hg3 (hrhs i hi)⟩

/-! ## The step itself, without coherence -/

theorem inA_regs_of_gshape {FA : RO → BitVec 64 → BlockShape → Prop}
    {R : RO} {b : Blk} {σ : RState} {t : MachineData} {pa qa : BitVec 64} {p : BlockShape}
    {Q : List ProjTableH} {qws : List (BitVec 64)} {mode : ConLeche.CheckMode}
    {lv : Handle} {block : List CInfoH} {hdr mw cw rw : List (BitVec 64)}
    (hgs : Dgen.GShape R b pa p lv block hdr mw cw rw)
    (hrsf : RsFields b p rw) (htgt : RsTgt p rw)
    (htop : b.top ≤ b.bw.length)
    (hcv : ∀ rc ∈ p.recs, G2.CVLiveN σ.store rc.cvR)
    (hQ : Tbl.TQAt pa p Q qa qws)
    (hlive : G2.ShapeLive σ.store p)
    (hfa : FA R pa p)
    (hnm : ∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, IsNameN σ.store rl.ctor)
    (hmlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hrhs : ∀ rc ∈ p.recs, ∀ rl ∈ rc.rules, LiveE σ.store rl.rhs)
    (hrdi : t.regs.rdi.toBitVec = pa) (hrsi : t.regs.rsi.toBitVec = qa) :
    InA.regs FA σ ⟨⟨mode, R, b, pa, p⟩, qa, qws, Q⟩ t := by
  have hsh : G2.ShapeHdr R b p hdr := GlueCbG.shapeHdr_of_gShape hgs
  have hbw : ∀ j (hj : j < p.recs.length), ∃ l : Nat,
      rw.getD (6 * j + 4) 0#64 = b.bb + BitVec.ofNat 64 (8 * l) ∧
      l + 2 * (p.recs[j]).rules.length ≤ b.bw.length ∧
      (∀ i (hi : i < (p.recs[j]).rules.length), ((p.recs[j]).rules[i]).rhs < 2 ^ 32) ∧
      ConLecheX86.Prove.F1.Decl.RulesAt b.bw l (p.recs[j]).rules := by
    intro j hj
    obtain ⟨l, haddr, hb2, hrh, hra⟩ := (hrsf.2 j hj).rules
    exact ⟨l, haddr, hb2, fun i hi => hrh _ (List.getElem_mem hi), hra⟩
  refine ⟨⟨hrdi, ⟨hdr, hgs.hdrIn, hsh⟩, hlive⟩, hrsi, hQ, hfa,
    ⟨hdr, hgs.hdrIn, hsh, hgs.nc, hgs.nr, fun j hj =>
      rs_entry_block hgs.rwIn hrsf htgt hbw j hj⟩,
    hcv, ?_, htop, hnm, hmlps, hrhs⟩
  intro ms hms
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hms
  exact ⟨(hgs.mem i hi).dname, (hgs.mem i hi).dlps⟩

end Part288

end ConLecheX86.Prove.F11.Blk
