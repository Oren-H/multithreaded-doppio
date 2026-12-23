import ConLecheX86.F2.Prove.Env.EnvFindProj

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env.TblWord ConLecheX86.F2.Prove.Env.TblWord

namespace ConLecheX86.F2.Prove.Env.FindProj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

variable [XHost]

/-- The registers that `env_find_proj` leaves alone beside the callee-saved ones. -/
def ArgKeep (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧
    s.regs.r11 = t.regs.r11

/-- **`env_find_proj` with the kept argument registers.** -/
def envFindProjKC : Contract FindArgs :=
  { envFindProjC with res := fun x t s => envFindProjC.res x t s ∧ ArgKeep t s }

/-- A return of `env_find_proj`, the argument registers kept. -/
theorem fpk_ret {x : FindArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hkeep : ArgKeep t.noMem st.noMem)
    (hres : envFindProjC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e) ∗ R)) :
    envFindProjKC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  rcases fp_ret hrsp hdf hsaved hkept hres hm with ⟨h1, h2, h3, h4⟩ | h
  · exact Or.inl ⟨h1, h2, h3, h4, hkeep⟩
  · exact absurd h.1 (by simp [envFindProjC])

def cutsK (x : FindArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "env_find_proj"
  pre
    | .entry => fun s => s = t ∧ s.df = false ∧ envFindProjC.args x s ∧ envFindProjC.acc x s ∧
        RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (envFindProjKC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem rk_entry {k : Nat} (hk : XInfixAt code k) (x : FindArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cutsK x R ra t).Region (envFindProjKC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hdf, ⟨⟨hok, hrep, ⟨v, hT⟩, hdi⟩, hsi⟩, ⟨hacc, hwE⟩, hrS⟩ := hpre
  subst hst
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨hwE0, hwE1, hwE2, hwE3⟩ := hwE
  have hdi' : s.regs.rdi.toBitVec.toNat + 5 < x.img.us.length := by rw [hdi]; exact name_word_lt hok hT
  have hL : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  rw [show envFindProjKC.pre x s.noMem = envFindProjC.pre x s.noMem from rfl, cpre]
  simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells]
  xrun hk
  ·
    have hnz : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
    rw [hdi] at hnz
    have hne : nw x.img.us x.n ≠ 0 := by rw [nw_eqU]; exact u32_neU hnz
    obtain ⟨kk, c, hc, hoff, hfind, -, htab⟩ := findTableV_of_nw hrep hT rfl hne
    have hcrec := hrep.crec kk c _ hc hoff
    have hetl := hrep.et_le
    have hcap := hrep.ews_cap
    have hb : nw x.img.us x.n + 6 ≤ x.e.ews.length := by have := hcrec.1; omega
    have ho32 := nw_ltU x.img.us x.n
    have hoN : (BitVec.ofNat 64 (nw x.img.us x.n)).toNat = nw x.img.us x.n := ofNat_toNat32 ho32
    rw [hdi, sw_nwU]
    xrun hk
    ·
      have hk4 : BitVec.setWidth 8 (x.e.ews.getD (BitVec.toNat (BitVec.ofNat 64 (nw x.img.us x.n) * 8#64) / 8)
          0#64) = 4#8 := by assumption
      have hc5 : (BitVec.setWidth 32 (x.e.ews.getD ((BitVec.ofNat 64 (nw x.img.us x.n) * 8#64 + 40#64).toNat / 8)
          0#64) == 0#32) = false := by assumption
      rw [idx_o ho32] at hk4
      rw [idx_o5 ho32] at hc5
      have hkind : kindOf x.e.ews (nw x.img.us x.n) = 4 := sw8_eq hk4
      have hc5' : c5Of x.e.ews (nw x.img.us x.n) ≠ 0 := sw32_ne hc5
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hkind, hc5'⟩)] at htab
      have hin := hrep.tables_in kk c _ hc hoff hkind hc5'
      have hpb : c5Of x.e.ews (nw x.img.us x.n) + 2 ≤ x.e.ews.length := by unfold tableWords at hin; omega
      have hp32 := lo32_lt (x.e.ews.getD (nw x.img.us x.n + 5) 0#64)
      have hpN : (BitVec.ofNat 64 (c5Of x.e.ews (nw x.img.us x.n))).toNat = c5Of x.e.ews (nw x.img.us x.n) :=
        ofNat_toNat32 hp32
      rw [idx_o5 ho32, sw_c5]
      xrun hk
      ·
        have hlt : s.regs.rsi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32
            (x.e.ews.getD (BitVec.ofNat 64 (c5Of x.e.ews (nw x.img.us x.n))).toNat 0#64 >>> 32))) = true := by
          assumption
        rw [hpN] at hlt
        have hi : x.i < (tableAt x.e.ews (c5Of x.e.ews (nw x.img.us x.n)) c).numFields := by
          have := ult_hi hlt; rw [hsi] at this; exact this
        xend
        refine fpk_ret rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
          (res_some htab hi ?_ ?_) hm
        · show TableAt x.e _ (x.e.eb + BitVec.ofNat 64 (c5Of x.e.ews (nw x.img.us x.n)) * 8#64)
            (x.e.eb + BitVec.ofNat 64 (nw x.img.us x.n) * 8#64) x.e.eb
          rw [mul8, mul8]
          exact tableAt_of_found hrep hc hoff hkind hc5'
        ·
          refine ⟨nw x.img.us x.n, c, ?_, hcrec, hfind⟩
          show x.e.eb + BitVec.ofNat 64 (nw x.img.us x.n) * 8#64 = _
          rw [mul8]
      ·
        have hge : s.regs.rsi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32
            (x.e.ews.getD (BitVec.ofNat 64 (c5Of x.e.ews (nw x.img.us x.n))).toNat 0#64 >>> 32))) = false := by
          assumption
        rw [hpN] at hge
        have hi : ¬x.i < (tableAt x.e.ews (c5Of x.e.ews (nw x.img.us x.n)) c).numFields := by
          have := ult_hi_false hge; rw [hsi] at this; exact this
        xend
        exact fpk_ret rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
          (res_none (proj_ge htab hi) rfl rfl rfl) hm
    ·
      have hk4 : (BitVec.setWidth 8 (x.e.ews.getD (BitVec.toNat (BitVec.ofNat 64 (nw x.img.us x.n) * 8#64) / 8)
          0#64) == 4#8) = false := by assumption
      rw [idx_o ho32] at hk4
      have hkind : kindOf x.e.ews (nw x.img.us x.n) ≠ 4 := sw8_ne hk4
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hkind h.1))] at htab
      xend
      exact fpk_ret rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
        (res_none (proj_none htab) rfl rfl rfl) hm
    ·
      have hc5 : BitVec.setWidth 32 (x.e.ews.getD ((BitVec.ofNat 64 (nw x.img.us x.n) * 8#64 + 40#64).toNat / 8)
          0#64) = 0#32 := by assumption
      rw [idx_o5 ho32] at hc5
      have hc5' : c5Of x.e.ews (nw x.img.us x.n) = 0 := sw32_eq hc5
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.2 hc5'))] at htab
      xend
      exact fpk_ret rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
        (res_none (proj_none htab) rfl rfl rfl) hm
  ·
    have hz : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    rw [hdi] at hz
    have h0 : nw x.img.us x.n = 0 := by rw [nw_eqU]; exact u32_eqU hz
    xend
    exact fpk_ret rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
      (res_none (proj_none (findTableV_of_nw_zero hrep h0)) rfl rfl rfl) hm

/-- **`env_find_proj` meets its contract with the kept argument registers.** -/
theorem findProjK_meets_code {k : Nat} (hk : XInfixAt code k) :
    envFindProjKC.Meets 0 (Kraken.Labels.label! "env_find_proj") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cutsK x R ra t).runs_label (fun | .entry => rk_entry hk x R ra t)
    .entry rfl ⟨rfl, hdf, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.Env.FindProj
