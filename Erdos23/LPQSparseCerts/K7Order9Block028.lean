module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0672 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1731,
  edges := [(0, 7), (0, 8), (1, 2), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(1, 3), (1, 4)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0672_valid : lpqSparseCertificateCheck lpqK7Order9Cert0672 = true := by
  decide +kernel

def lpqK7Order9Cert0673 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1735,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0673_valid : lpqSparseCertificateCheck lpqK7Order9Cert0673 = true := by
  decide +kernel

def lpqK7Order9Cert0674 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1741,
  edges := [(0, 6), (1, 5), (1, 8), (2, 3), (2, 8), (3, 7), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0674_valid : lpqSparseCertificateCheck lpqK7Order9Cert0674 = true := by
  decide +kernel

def lpqK7Order9Cert0675 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1745,
  edges := [(0, 5), (1, 7), (1, 8), (2, 4), (2, 8), (3, 4), (3, 7), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 2), (0, 3), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(239, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0675_valid : lpqSparseCertificateCheck lpqK7Order9Cert0675 = true := by
  decide +kernel

def lpqK7Order9Cert0676 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1747,
  edges := [(0, 4), (1, 6), (1, 7), (2, 5), (2, 7), (3, 5), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 1), (0, 2), (0, 3)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0676_valid : lpqSparseCertificateCheck lpqK7Order9Cert0676 = true := by
  decide +kernel

def lpqK7Order9Cert0677 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1749,
  edges := [(0, 8), (1, 6), (1, 7), (2, 3), (2, 7), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0677_valid : lpqSparseCertificateCheck lpqK7Order9Cert0677 = true := by
  decide +kernel

def lpqK7Order9Cert0678 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1750,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (6, 7), (6, 8)],
  demands := [(0, 4), (0, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0678_valid : lpqSparseCertificateCheck lpqK7Order9Cert0678 = true := by
  decide +kernel

def lpqK7Order9Cert0679 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1751,
  edges := [(0, 3), (1, 7), (1, 8), (2, 6), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7)],
  demands := [(0, 1), (0, 2), (0, 4), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0679_valid : lpqSparseCertificateCheck lpqK7Order9Cert0679 = true := by
  decide +kernel

def lpqK7Order9Cert0680 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1752,
  edges := [(0, 7), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (3, 7), (4, 8), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0680_valid : lpqSparseCertificateCheck lpqK7Order9Cert0680 = true := by
  decide +kernel

def lpqK7Order9Cert0681 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1759,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 6), (2, 7), (3, 4), (3, 8), (4, 5), (5, 6), (5, 7)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0681_valid : lpqSparseCertificateCheck lpqK7Order9Cert0681 = true := by
  decide +kernel

def lpqK7Order9Cert0682 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1760,
  edges := [(0, 6), (0, 8), (1, 5), (1, 8), (2, 5), (2, 6), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0682_valid : lpqSparseCertificateCheck lpqK7Order9Cert0682 = true := by
  decide +kernel

def lpqK7Order9Cert0683 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1761,
  edges := [(0, 3), (1, 6), (1, 8), (2, 5), (2, 8), (3, 7), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 1), (0, 2), (0, 4)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0683_valid : lpqSparseCertificateCheck lpqK7Order9Cert0683 = true := by
  decide +kernel

def lpqK7Order9Cert0684 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1768,
  edges := [(0, 8), (1, 5), (1, 7), (2, 4), (2, 6), (3, 5), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0684_valid : lpqSparseCertificateCheck lpqK7Order9Cert0684 = true := by
  decide +kernel

def lpqK7Order9Cert0685 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1769,
  edges := [(0, 8), (1, 6), (1, 7), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7)],
  demands := [(0, 1), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0685_valid : lpqSparseCertificateCheck lpqK7Order9Cert0685 = true := by
  decide +kernel

def lpqK7Order9Cert0686 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1770,
  edges := [(0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0686_valid : lpqSparseCertificateCheck lpqK7Order9Cert0686 = true := by
  decide +kernel

def lpqK7Order9Cert0687 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1773,
  edges := [(0, 7), (0, 8), (1, 5), (1, 8), (2, 5), (2, 7), (3, 4), (3, 6), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0687_valid : lpqSparseCertificateCheck lpqK7Order9Cert0687 = true := by
  decide +kernel

def lpqK7Order9Cert0688 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1783,
  edges := [(0, 7), (0, 8), (1, 6), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (1, 3)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0688_valid : lpqSparseCertificateCheck lpqK7Order9Cert0688 = true := by
  decide +kernel

def lpqK7Order9Cert0689 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1785,
  edges := [(0, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0689_valid : lpqSparseCertificateCheck lpqK7Order9Cert0689 = true := by
  decide +kernel

def lpqK7Order9Cert0690 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1786,
  edges := [(0, 6), (1, 5), (1, 8), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0690_valid : lpqSparseCertificateCheck lpqK7Order9Cert0690 = true := by
  decide +kernel

def lpqK7Order9Cert0691 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1787,
  edges := [(0, 7), (0, 8), (1, 5), (1, 8), (2, 3), (2, 7), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0691_valid : lpqSparseCertificateCheck lpqK7Order9Cert0691 = true := by
  decide +kernel

def lpqK7Order9Cert0692 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1788,
  edges := [(0, 7), (0, 8), (1, 3), (2, 4), (2, 5), (2, 6), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 5), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0692_valid : lpqSparseCertificateCheck lpqK7Order9Cert0692 = true := by
  decide +kernel

def lpqK7Order9Cert0693 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1789,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0693_valid : lpqSparseCertificateCheck lpqK7Order9Cert0693 = true := by
  decide +kernel

def lpqK7Order9Cert0694 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1803,
  edges := [(0, 6), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0694_valid : lpqSparseCertificateCheck lpqK7Order9Cert0694 = true := by
  decide +kernel

def lpqK7Order9Cert0695 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1804,
  edges := [(0, 5), (0, 6), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0695_valid : lpqSparseCertificateCheck lpqK7Order9Cert0695 = true := by
  decide +kernel

end Erdos23
