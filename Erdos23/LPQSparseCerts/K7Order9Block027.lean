module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0648 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1616,
  edges := [(0, 8), (1, 5), (1, 8), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 2), (0, 3), (1, 3), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(110, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0648_valid : lpqSparseCertificateCheck lpqK7Order9Cert0648 = true := by
  decide +kernel

def lpqK7Order9Cert0649 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1617,
  edges := [(0, 5), (1, 7), (1, 8), (2, 5), (2, 8), (3, 4), (3, 7), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3), (0, 6), (2, 3), (4, 5), (5, 7)],
  weights := [25, 49, 25, 25, 25, 25],
  dualCuts := [(237, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0649_valid : lpqSparseCertificateCheck lpqK7Order9Cert0649 = true := by
  decide +kernel

def lpqK7Order9Cert0650 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1618,
  edges := [(0, 7), (1, 6), (1, 7), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 2), (0, 4), (1, 4)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0650_valid : lpqSparseCertificateCheck lpqK7Order9Cert0650 = true := by
  decide +kernel

def lpqK7Order9Cert0651 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1628,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 6), (4, 5), (4, 7), (5, 8), (6, 7), (7, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0651_valid : lpqSparseCertificateCheck lpqK7Order9Cert0651 = true := by
  decide +kernel

def lpqK7Order9Cert0652 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1648,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (6, 7), (6, 8)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0652_valid : lpqSparseCertificateCheck lpqK7Order9Cert0652 = true := by
  decide +kernel

def lpqK7Order9Cert0653 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1659,
  edges := [(0, 8), (1, 6), (1, 8), (2, 3), (2, 7), (3, 5), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 3), (1, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0653_valid : lpqSparseCertificateCheck lpqK7Order9Cert0653 = true := by
  decide +kernel

def lpqK7Order9Cert0654 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1663,
  edges := [(0, 8), (1, 7), (1, 8), (2, 6), (2, 7), (3, 4), (3, 5), (4, 6), (4, 8), (5, 6), (5, 7)],
  demands := [(0, 2), (0, 5)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0654_valid : lpqSparseCertificateCheck lpqK7Order9Cert0654 = true := by
  decide +kernel

def lpqK7Order9Cert0655 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1665,
  edges := [(0, 6), (1, 6), (1, 8), (2, 5), (2, 8), (3, 4), (3, 7), (4, 5), (4, 8), (5, 7), (6, 7), (7, 8)],
  demands := [(0, 2), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0655_valid : lpqSparseCertificateCheck lpqK7Order9Cert0655 = true := by
  decide +kernel

def lpqK7Order9Cert0656 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1666,
  edges := [(0, 7), (0, 8), (1, 6), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0656_valid : lpqSparseCertificateCheck lpqK7Order9Cert0656 = true := by
  decide +kernel

def lpqK7Order9Cert0657 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1671,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (5, 6)],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0657_valid : lpqSparseCertificateCheck lpqK7Order9Cert0657 = true := by
  decide +kernel

def lpqK7Order9Cert0658 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1672,
  edges := [(0, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6)],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0658_valid : lpqSparseCertificateCheck lpqK7Order9Cert0658 = true := by
  decide +kernel

def lpqK7Order9Cert0659 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1673,
  edges := [(0, 8), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7)],
  demands := [(0, 2), (0, 5), (1, 2), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(54, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0659_valid : lpqSparseCertificateCheck lpqK7Order9Cert0659 = true := by
  decide +kernel

def lpqK7Order9Cert0660 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1674,
  edges := [(0, 7), (0, 8), (1, 6), (2, 6), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 4), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0660_valid : lpqSparseCertificateCheck lpqK7Order9Cert0660 = true := by
  decide +kernel

def lpqK7Order9Cert0661 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1675,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 5), (2, 6), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3), (1, 5), (1, 6), (4, 7), (4, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(13, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0661_valid : lpqSparseCertificateCheck lpqK7Order9Cert0661 = true := by
  decide +kernel

def lpqK7Order9Cert0662 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1676,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 3), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0662_valid : lpqSparseCertificateCheck lpqK7Order9Cert0662 = true := by
  decide +kernel

def lpqK7Order9Cert0663 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1684,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6)],
  demands := [(1, 2), (3, 7), (3, 8)],
  weights := [25, 25, 25],
  dualCuts := [(62, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0663_valid : lpqSparseCertificateCheck lpqK7Order9Cert0663 = true := by
  decide +kernel

def lpqK7Order9Cert0664 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1685,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6)],
  demands := [(3, 7), (3, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0664_valid : lpqSparseCertificateCheck lpqK7Order9Cert0664 = true := by
  decide +kernel

def lpqK7Order9Cert0665 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1702,
  edges := [(0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0665_valid : lpqSparseCertificateCheck lpqK7Order9Cert0665 = true := by
  decide +kernel

def lpqK7Order9Cert0666 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1705,
  edges := [(0, 4), (0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0666_valid : lpqSparseCertificateCheck lpqK7Order9Cert0666 = true := by
  decide +kernel

def lpqK7Order9Cert0667 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1706,
  edges := [(0, 4), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0667_valid : lpqSparseCertificateCheck lpqK7Order9Cert0667 = true := by
  decide +kernel

def lpqK7Order9Cert0668 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1725,
  edges := [(0, 4), (1, 3), (2, 4), (2, 7), (2, 8), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 5), (0, 6), (1, 7), (1, 8), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(242, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0668_valid : lpqSparseCertificateCheck lpqK7Order9Cert0668 = true := by
  decide +kernel

def lpqK7Order9Cert0669 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1726,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6)],
  demands := [(0, 4), (0, 6), (1, 7), (1, 8), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(61, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0669_valid : lpqSparseCertificateCheck lpqK7Order9Cert0669 = true := by
  decide +kernel

def lpqK7Order9Cert0670 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1727,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 5), (0, 6), (2, 5), (2, 6), (4, 7), (4, 8)],
  weights := [25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(241, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0670_valid : lpqSparseCertificateCheck lpqK7Order9Cert0670 = true := by
  decide +kernel

def lpqK7Order9Cert0671 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1728,
  edges := [(0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(240, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0671_valid : lpqSparseCertificateCheck lpqK7Order9Cert0671 = true := by
  decide +kernel

end Erdos23
