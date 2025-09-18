This patch is for converting format strings such as:


eprintln!("Foo Bar {:?}. Testing {}", a, b)

into

eprintln!("Foo Bar {a:?}. Tesing {b}")


Command -

cfr -c patch.cocci target.rs --import-pyfile helper.py
