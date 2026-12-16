module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0624 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1534,
  edges := [(0, 8), (1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0624_valid : lpqSparseCertificateCheck lpqK7Order9Cert0624 = true := by
  decide +kernel

def lpqK7Order9Cert0625 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1556,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 6), (2, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(223, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0625_valid : lpqSparseCertificateCheck lpqK7Order9Cert0625 = true := by
  decide +kernel

def lpqK7Order9Cert0626 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1557,
  edges := [(0, 8), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 4), (1, 4)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0626_valid : lpqSparseCertificateCheck lpqK7Order9Cert0626 = true := by
  decide +kernel

def lpqK7Order9Cert0627 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1558,
  edges := [(0, 7), (1, 6), (2, 3), (2, 8), (3, 5), (4, 5), (4, 6), (4, 7), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 1), (0, 3), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0627_valid : lpqSparseCertificateCheck lpqK7Order9Cert0627 = true := by
  decide +kernel

def lpqK7Order9Cert0628 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1564,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6), (6, 8)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0628_valid : lpqSparseCertificateCheck lpqK7Order9Cert0628 = true := by
  decide +kernel

def lpqK7Order9Cert0629 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1567,
  edges := [(0, 7), (0, 8), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 6), (5, 6)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 7), (1, 8), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (2 : ℚ))), (17, ((25 : ℚ) / (2 : ℚ))), (59, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0629_valid : lpqSparseCertificateCheck lpqK7Order9Cert0629 = true := by
  decide +kernel

def lpqK7Order9Cert0630 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1569,
  edges := [(0, 3), (1, 2), (2, 4), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 5), (0, 6), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0630_valid : lpqSparseCertificateCheck lpqK7Order9Cert0630 = true := by
  decide +kernel

def lpqK7Order9Cert0631 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1571,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 2), (1, 2), (1, 4), (2, 3), (5, 6)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0631_valid : lpqSparseCertificateCheck lpqK7Order9Cert0631 = true := by
  decide +kernel

def lpqK7Order9Cert0632 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1572,
  edges := [(0, 7), (0, 8), (1, 6), (2, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 2), (1, 2), (2, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0632_valid : lpqSparseCertificateCheck lpqK7Order9Cert0632 = true := by
  decide +kernel

def lpqK7Order9Cert0633 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1576,
  edges := [(0, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (5, 6)],
  demands := [(0, 4), (0, 7), (0, 8), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(239, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0633_valid : lpqSparseCertificateCheck lpqK7Order9Cert0633 = true := by
  decide +kernel

def lpqK7Order9Cert0634 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1577,
  edges := [(0, 5), (0, 6), (1, 4), (2, 3), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0634_valid : lpqSparseCertificateCheck lpqK7Order9Cert0634 = true := by
  decide +kernel

def lpqK7Order9Cert0635 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1582,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0635_valid : lpqSparseCertificateCheck lpqK7Order9Cert0635 = true := by
  decide +kernel

def lpqK7Order9Cert0636 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1583,
  edges := [(0, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0636_valid : lpqSparseCertificateCheck lpqK7Order9Cert0636 = true := by
  decide +kernel

def lpqK7Order9Cert0637 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1584,
  edges := [(0, 6), (1, 6), (1, 8), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0637_valid : lpqSparseCertificateCheck lpqK7Order9Cert0637 = true := by
  decide +kernel

def lpqK7Order9Cert0638 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1585,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0638_valid : lpqSparseCertificateCheck lpqK7Order9Cert0638 = true := by
  decide +kernel

def lpqK7Order9Cert0639 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1586,
  edges := [(0, 8), (1, 6), (2, 5), (2, 7), (3, 4), (3, 6), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (7, 8)],
  demands := [(0, 1), (1, 5)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0639_valid : lpqSparseCertificateCheck lpqK7Order9Cert0639 = true := by
  decide +kernel

def lpqK7Order9Cert0640 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1591,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 7), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0640_valid : lpqSparseCertificateCheck lpqK7Order9Cert0640 = true := by
  decide +kernel

def lpqK7Order9Cert0641 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1592,
  edges := [(0, 4), (1, 2), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 5), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(3, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0641_valid : lpqSparseCertificateCheck lpqK7Order9Cert0641 = true := by
  decide +kernel

def lpqK7Order9Cert0642 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1594,
  edges := [(0, 3), (1, 2), (1, 7), (1, 8), (2, 4), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0642_valid : lpqSparseCertificateCheck lpqK7Order9Cert0642 = true := by
  decide +kernel

def lpqK7Order9Cert0643 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1595,
  edges := [(0, 8), (1, 7), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 8), (6, 7)],
  demands := [(0, 1), (0, 6), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0643_valid : lpqSparseCertificateCheck lpqK7Order9Cert0643 = true := by
  decide +kernel

def lpqK7Order9Cert0644 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1596,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 3), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0644_valid : lpqSparseCertificateCheck lpqK7Order9Cert0644 = true := by
  decide +kernel

def lpqK7Order9Cert0645 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1599,
  edges := [(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0645_valid : lpqSparseCertificateCheck lpqK7Order9Cert0645 = true := by
  decide +kernel

def lpqK7Order9Cert0646 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1614,
  edges := [(0, 8), (1, 4), (2, 7), (2, 8), (3, 6), (3, 7), (4, 6), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (0, 4), (1, 7), (1, 8), (2, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(45, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0646_valid : lpqSparseCertificateCheck lpqK7Order9Cert0646 = true := by
  decide +kernel

def lpqK7Order9Cert0647 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1615,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 7), (3, 4), (3, 6), (4, 5), (6, 7), (6, 8)],
  demands := [(0, 2), (0, 4), (1, 4), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0647_valid : lpqSparseCertificateCheck lpqK7Order9Cert0647 = true := by
  decide +kernel

end Erdos23
