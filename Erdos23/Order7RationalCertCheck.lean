module

public import Erdos23.RationalLDLT

public section

namespace Erdos23

/-- Kernel-verified exact integer-scaled rational LDL^T PSD proofs for
representative SOS blocks from
dditional_source/erdos23-barriers-order9/certificates/cert_o7_global_10_219.json.gz. -/

def o7GlobalBlock5_11_S : ℤ := 70494510240
def o7GlobalBlock5_11_Q_data : Array (Array ℤ) := #[
  #[5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 32, -12, 14, -12, 14, -24, 2, -1, -1, -2],
  #[0, -12, 32, 14, -12, -24, 14, 2, -1, -1, -2],
  #[0, 14, 14, 34, -24, -9, -9, 5, -2, -2, -5],
  #[0, -12, -12, -24, 32, 14, 14, 2, -1, -1, -2],
  #[0, 14, -24, -9, 14, 34, -9, 5, -2, -2, -5],
  #[0, -24, 14, -9, 14, -9, 34, 5, -2, -2, -5],
  #[0, 2, 2, 5, 2, 5, 5, 12, -4, -4, -7],
  #[0, -1, -1, -2, -1, -2, -2, -4, 41, -32, 4],
  #[0, -1, -1, -2, -1, -2, -2, -4, -32, 41, 4],
  #[0, -2, -2, -5, -2, -5, -5, -7, 4, 4, 12],
]
def o7GlobalBlock5_11_L_data : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, -12, 220, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 14, 154, 72, 0, 0, 0, 0, 0, 0, 0],
  #[0, -12, -132, -36, 28, 0, 0, 0, 0, 0, 0],
  #[0, 14, -150, -10, 14, 280, 0, 0, 0, 0, 0],
  #[0, -24, 40, -10, 14, 28, 28, 0, 0, 0, 0],
  #[0, 2, 22, 11, 11, 88, 8, 198, 0, 0, 0],
  #[0, -1, -11, -3, -5, -33, -3, -55, 2851, 0, 0],
  #[0, -1, -11, -3, -5, -33, -3, -55, -2405, 223, 0],
  #[0, -2, -22, -11, -11, -88, -8, -58, 100, 50, 1],
]
def o7GlobalBlock5_11_D_data : Array ℤ := #[
  352472551200, 2202953445, 40053699, 195818084, 1258830540, 10172368, 1007064432, 12715460, 343420, 16188480, 411816686400
]
def o7GlobalBlock5_11_Q (i j : Fin 11) : ℤ := (o7GlobalBlock5_11_Q_data[i.val]!).getD j.val 0
def o7GlobalBlock5_11_L (i : Fin 11) (k : Fin 11) : ℤ := (o7GlobalBlock5_11_L_data[i.val]!).getD k.val 0
def o7GlobalBlock5_11_D (k : Fin 11) : ℤ := o7GlobalBlock5_11_D_data.getD k.val 0
theorem o7GlobalBlock5_11_S_pos : 0 < o7GlobalBlock5_11_S := by decide
theorem o7GlobalBlock5_11_D_nonneg : ∀ k : Fin 11, 0 ≤ o7GlobalBlock5_11_D k := by decide
theorem o7GlobalBlock5_11_ldlt_eq : ∀ i j : Fin 11, o7GlobalBlock5_11_S * o7GlobalBlock5_11_Q i j = ∑ k : Fin 11, o7GlobalBlock5_11_L i k * o7GlobalBlock5_11_D k * o7GlobalBlock5_11_L j k := by decide
theorem o7GlobalBlock5_11_psd : ∀ v : Fin 11 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7GlobalBlock5_11_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd o7GlobalBlock5_11_S o7GlobalBlock5_11_S_pos o7GlobalBlock5_11_Q o7GlobalBlock5_11_L o7GlobalBlock5_11_D o7GlobalBlock5_11_D_nonneg o7GlobalBlock5_11_ldlt_eq

def o7GlobalBlock5_13_S : ℤ := 441048
def o7GlobalBlock5_13_Q_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 92, -44, 48, -2, -46, -2, -4, -44, 48, -46],
  #[0, -44, 92, 48, -44, 48, -2, -46, -2, -46, -4],
  #[0, 48, 48, 96, -46, 2, -4, -50, -46, 2, -50],
  #[0, -2, -44, -46, 92, 48, -44, 48, -2, -4, -46],
  #[0, -46, 48, 2, 48, 96, -46, 2, -4, -50, -50],
  #[0, -2, -2, -4, -44, -46, 92, 48, -44, -46, 48],
  #[0, -4, -46, -50, 48, 2, 48, 96, -46, -50, 2],
  #[0, -44, -2, -46, -2, -4, -44, -46, 92, 48, 48],
  #[0, 48, -46, 2, -4, -50, -46, -50, 48, 96, 2],
  #[0, -46, -4, -50, -46, -50, 48, 2, 48, 2, 96],
]
def o7GlobalBlock5_13_L_data : Array (Array ℤ) := #[
  #[0, 0, 0, 0],
  #[46, 0, 0, 0],
  #[-22, 816, 0, 0],
  #[24, 816, 0, 0],
  #[-1, -517, 47, 0],
  #[-23, 299, 47, 0],
  #[-1, -34, -34, 1],
  #[-2, -551, 13, 1],
  #[-22, -265, -13, -1],
  #[24, -265, -13, -1],
  #[-23, -299, -47, 0],
]
def o7GlobalBlock5_13_D_data : Array ℤ := #[
  19176, 47, 12673, 25852920
]
def o7GlobalBlock5_13_Q (i j : Fin 11) : ℤ := (o7GlobalBlock5_13_Q_data[i.val]!).getD j.val 0
def o7GlobalBlock5_13_L (i : Fin 11) (k : Fin 4) : ℤ := (o7GlobalBlock5_13_L_data[i.val]!).getD k.val 0
def o7GlobalBlock5_13_D (k : Fin 4) : ℤ := o7GlobalBlock5_13_D_data.getD k.val 0
theorem o7GlobalBlock5_13_S_pos : 0 < o7GlobalBlock5_13_S := by decide
theorem o7GlobalBlock5_13_D_nonneg : ∀ k : Fin 4, 0 ≤ o7GlobalBlock5_13_D k := by decide
theorem o7GlobalBlock5_13_ldlt_eq : ∀ i j : Fin 11, o7GlobalBlock5_13_S * o7GlobalBlock5_13_Q i j = ∑ k : Fin 4, o7GlobalBlock5_13_L i k * o7GlobalBlock5_13_D k * o7GlobalBlock5_13_L j k := by decide
theorem o7GlobalBlock5_13_psd : ∀ v : Fin 11 → ℝ, 0 ≤ ratQuadForm (fun i j => (o7GlobalBlock5_13_Q i j : ℚ)) v :=
  int_ldlt_factorization_psd o7GlobalBlock5_13_S o7GlobalBlock5_13_S_pos o7GlobalBlock5_13_Q o7GlobalBlock5_13_L o7GlobalBlock5_13_D o7GlobalBlock5_13_D_nonneg o7GlobalBlock5_13_ldlt_eq

end Erdos23
