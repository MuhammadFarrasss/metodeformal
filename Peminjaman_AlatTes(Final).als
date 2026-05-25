module PeminjamanAlatTes

// 1. SIGNATURES 
// entitas untuk pengguna yang meminjam 
sig User {}

// entitas untuk barang yang dipinjam 
sig Tool {}

// 2. RELATIONSHIPS 
sig BorrowRecord {
    borrower: one User, // tiap catatan peminjaman pasti milik tepat satu pengguna
    item: one Tool      // tiap catatan peminjaman mencatat tepat satu barang
}


// 3. PREDICATES (Fungsi/Perilaku Sistem)

// Predikat 1: Mengecek apakah suatu barang tes sedang tersedia (tidak ada di catatan peminjaman)
pred isAvailable[t: Tool] {
    no r: BorrowRecord | r.item = t
}

// Predikat 2: Menunjukkan skenario di mana seorang pengguna meminjam alat tes tertentu
pred borrowTool[u: User, t: Tool] {
    some r: BorrowRecord | r.borrower = u and r.item = t
}

// Predikat 3: Mengecek skenario di mana seorang pengguna meminjam lebih dari satu alat tes
pred borrowMultiple[u: User] {
    # { r: BorrowRecord | r.borrower = u } > 1
}

// 4. CONSTRAINTS (Fakta / Aturan Bisnis)
fact AturanPeminjaman {
    // 1. Satu alat tes tidak bisa dipinjam dalam dua catatan berbeda secara bersamaan
    all disj r1, r2: BorrowRecord | r1.item != r2.item

    // 2. Pengguna tidak boleh meminjam alat yang sama dua kali di catatan yang berbeda
    all disj r1, r2: BorrowRecord | (r1.borrower = r2.borrower) implies (r1.item != r2.item)

    // 3. Batas maksimal seorang pengguna meminjam alat tes adalah 3 alat
    all u: User | #{ r: BorrowRecord | r.borrower = u } <= 3

    // 4. Setiap alat tes maksimal hanya terikat pada 1 catatan peminjaman
    all t: Tool | #{ r: BorrowRecord | r.item = t } <= 1

    // 5. Jumlah total transaksi peminjaman tidak boleh melebihi jumlah ketersediaan alat tes
    #BorrowRecord <= #Tool

    // 6. Jika ada transaksi peminjaman, maka wajib ada entitas Pengguna dan Alat di dalam sistem
    some BorrowRecord implies (some User and some Tool)

    // 7. Pengguna yang meminjam wajib merupakan bagian dari entitas User yang terdaftar
    all r: BorrowRecord | r.borrower in User

    // 8. Alat tes yang dipinjam wajib merupakan bagian dari entitas Tool yang terdaftar
    all r: BorrowRecord | r.item in Tool

    // 9. Jika pengguna tidak ada di daftar peminjam, maka jumlah barang bawaannya pasti 0
    all u: User | u not in BorrowRecord.borrower implies #{ r: BorrowRecord | r.borrower = u } = 0

    // 10. Jika alat tidak tercatat di BorrowRecord, maka statusnya wajib tersedia (isAvailable)
    all t: Tool | t not in BorrowRecord.item implies isAvailable[t]
}

// 5. MODEL CHECKING
// Menjalankan minimal 5 skenario check/run

// Skenario 1: Simulasi alat yang tersedia
run isAvailable for 3

// Skenario 2: Simulasi satu pengguna meminjam alat
run borrowTool for 3

// Skenario 3: Simulasi satu pengguna meminjam lebih dari 1 alat
run borrowMultiple for 5

// Skenario 4: Menguji agar tidak ada barang yang dipinjam lebih dari 1
assert UjiPinjamGanda {
    all disj r1, r2: BorrowRecord | r1.item != r2.item
}
check UjiPinjamGanda for 5

// Skenario 5: Menguji (Assert) kepatuhan batas maksimal peminjaman
assert UjiBatasPinjam {
    all u: User | #{ r: BorrowRecord | r.borrower = u } <= 3
}
check UjiBatasPinjam for 5
