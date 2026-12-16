module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0624 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1862,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0624_valid : lpqSparseCertificateCheck lpqOrder10Cert0624 = true := by
  decide +kernel

def lpqOrder10Cert0625 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1866,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0625_valid : lpqSparseCertificateCheck lpqOrder10Cert0625 = true := by
  decide +kernel

def lpqOrder10Cert0626 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1867,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0626_valid : lpqSparseCertificateCheck lpqOrder10Cert0626 = true := by
  decide +kernel

def lpqOrder10Cert0627 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1868,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0627_valid : lpqSparseCertificateCheck lpqOrder10Cert0627 = true := by
  decide +kernel

def lpqOrder10Cert0628 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1872,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(0, 9), (3, 9), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0628_valid : lpqSparseCertificateCheck lpqOrder10Cert0628 = true := by
  decide +kernel

def lpqOrder10Cert0629 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1879,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(0, 2), (2, 3), (4, 6), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0629_valid : lpqSparseCertificateCheck lpqOrder10Cert0629 = true := by
  decide +kernel

def lpqOrder10Cert0630 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1881,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(4, 6), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0630_valid : lpqSparseCertificateCheck lpqOrder10Cert0630 = true := by
  decide +kernel

def lpqOrder10Cert0631 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1890,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (7, 9)],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0631_valid : lpqSparseCertificateCheck lpqOrder10Cert0631 = true := by
  decide +kernel

def lpqOrder10Cert0632 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1897,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0632_valid : lpqSparseCertificateCheck lpqOrder10Cert0632 = true := by
  decide +kernel

def lpqOrder10Cert0633 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1903,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (7, 8), (7, 9)],
  demands := [(1, 6), (2, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0633_valid : lpqSparseCertificateCheck lpqOrder10Cert0633 = true := by
  decide +kernel

def lpqOrder10Cert0634 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1905,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0634_valid : lpqSparseCertificateCheck lpqOrder10Cert0634 = true := by
  decide +kernel

def lpqOrder10Cert0635 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1910,
  edges := [(0, 6), (0, 8), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  demands := [(0, 7), (1, 6), (1, 8), (2, 6), (2, 8), (6, 9)],
  weights := [25, 49, 25, 49, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0635_valid : lpqSparseCertificateCheck lpqOrder10Cert0635 = true := by
  decide +kernel

def lpqOrder10Cert0636 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1915,
  edges := [(0, 6), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (7, 8), (7, 9)],
  demands := [(1, 6), (2, 6), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0636_valid : lpqSparseCertificateCheck lpqOrder10Cert0636 = true := by
  decide +kernel

def lpqOrder10Cert0637 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1923,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (7, 8), (7, 9)],
  demands := [(1, 6), (2, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0637_valid : lpqSparseCertificateCheck lpqOrder10Cert0637 = true := by
  decide +kernel

def lpqOrder10Cert0638 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1928,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0638_valid : lpqSparseCertificateCheck lpqOrder10Cert0638 = true := by
  decide +kernel

def lpqOrder10Cert0639 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1929,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 8)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0639_valid : lpqSparseCertificateCheck lpqOrder10Cert0639 = true := by
  decide +kernel

def lpqOrder10Cert0640 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1930,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0640_valid : lpqSparseCertificateCheck lpqOrder10Cert0640 = true := by
  decide +kernel

def lpqOrder10Cert0641 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1931,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0641_valid : lpqSparseCertificateCheck lpqOrder10Cert0641 = true := by
  decide +kernel

def lpqOrder10Cert0642 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1935,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 8), (6, 8)],
  demands := [(1, 8), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0642_valid : lpqSparseCertificateCheck lpqOrder10Cert0642 = true := by
  decide +kernel

def lpqOrder10Cert0643 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1938,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 8), (6, 8), (8, 9)],
  demands := [(3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(188, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0643_valid : lpqSparseCertificateCheck lpqOrder10Cert0643 = true := by
  decide +kernel

def lpqOrder10Cert0644 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1940,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 8), (7, 9)],
  demands := [(1, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0644_valid : lpqSparseCertificateCheck lpqOrder10Cert0644 = true := by
  decide +kernel

def lpqOrder10Cert0645 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1943,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0645_valid : lpqSparseCertificateCheck lpqOrder10Cert0645 = true := by
  decide +kernel

def lpqOrder10Cert0646 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1949,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(141, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0646_valid : lpqSparseCertificateCheck lpqOrder10Cert0646 = true := by
  decide +kernel

def lpqOrder10Cert0647 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1950,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (2, 5), (3, 5), (4, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0647_valid : lpqSparseCertificateCheck lpqOrder10Cert0647 = true := by
  decide +kernel

end Erdos23
