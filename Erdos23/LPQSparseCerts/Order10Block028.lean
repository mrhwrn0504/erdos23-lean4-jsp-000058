module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0672 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2015,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0672_valid : lpqSparseCertificateCheck lpqOrder10Cert0672 = true := by
  decide +kernel

def lpqOrder10Cert0673 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2016,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0673_valid : lpqSparseCertificateCheck lpqOrder10Cert0673 = true := by
  decide +kernel

def lpqOrder10Cert0674 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2017,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0674_valid : lpqSparseCertificateCheck lpqOrder10Cert0674 = true := by
  decide +kernel

def lpqOrder10Cert0675 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2018,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0675_valid : lpqSparseCertificateCheck lpqOrder10Cert0675 = true := by
  decide +kernel

def lpqOrder10Cert0676 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2019,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0676_valid : lpqSparseCertificateCheck lpqOrder10Cert0676 = true := by
  decide +kernel

def lpqOrder10Cert0677 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2035,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (4, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0677_valid : lpqSparseCertificateCheck lpqOrder10Cert0677 = true := by
  decide +kernel

def lpqOrder10Cert0678 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2036,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (4, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0678_valid : lpqSparseCertificateCheck lpqOrder10Cert0678 = true := by
  decide +kernel

def lpqOrder10Cert0679 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2037,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0679_valid : lpqSparseCertificateCheck lpqOrder10Cert0679 = true := by
  decide +kernel

def lpqOrder10Cert0680 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2038,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0680_valid : lpqSparseCertificateCheck lpqOrder10Cert0680 = true := by
  decide +kernel

def lpqOrder10Cert0681 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2039,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0681_valid : lpqSparseCertificateCheck lpqOrder10Cert0681 = true := by
  decide +kernel

def lpqOrder10Cert0682 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2049,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0682_valid : lpqSparseCertificateCheck lpqOrder10Cert0682 = true := by
  decide +kernel

def lpqOrder10Cert0683 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2050,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0683_valid : lpqSparseCertificateCheck lpqOrder10Cert0683 = true := by
  decide +kernel

def lpqOrder10Cert0684 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2051,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0684_valid : lpqSparseCertificateCheck lpqOrder10Cert0684 = true := by
  decide +kernel

def lpqOrder10Cert0685 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2056,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0685_valid : lpqSparseCertificateCheck lpqOrder10Cert0685 = true := by
  decide +kernel

def lpqOrder10Cert0686 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2057,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0686_valid : lpqSparseCertificateCheck lpqOrder10Cert0686 = true := by
  decide +kernel

def lpqOrder10Cert0687 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2058,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0687_valid : lpqSparseCertificateCheck lpqOrder10Cert0687 = true := by
  decide +kernel

def lpqOrder10Cert0688 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2059,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0688_valid : lpqSparseCertificateCheck lpqOrder10Cert0688 = true := by
  decide +kernel

def lpqOrder10Cert0689 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2060,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0689_valid : lpqSparseCertificateCheck lpqOrder10Cert0689 = true := by
  decide +kernel

def lpqOrder10Cert0690 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2061,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0690_valid : lpqSparseCertificateCheck lpqOrder10Cert0690 = true := by
  decide +kernel

def lpqOrder10Cert0691 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2069,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0691_valid : lpqSparseCertificateCheck lpqOrder10Cert0691 = true := by
  decide +kernel

def lpqOrder10Cert0692 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2070,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0692_valid : lpqSparseCertificateCheck lpqOrder10Cert0692 = true := by
  decide +kernel

def lpqOrder10Cert0693 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2071,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0693_valid : lpqSparseCertificateCheck lpqOrder10Cert0693 = true := by
  decide +kernel

def lpqOrder10Cert0694 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2072,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0694_valid : lpqSparseCertificateCheck lpqOrder10Cert0694 = true := by
  decide +kernel

def lpqOrder10Cert0695 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2073,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0695_valid : lpqSparseCertificateCheck lpqOrder10Cert0695 = true := by
  decide +kernel

end Erdos23
