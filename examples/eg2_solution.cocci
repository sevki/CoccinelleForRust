@find@
expression y1, y2;
identifier i;
@@

-let i = &[y1; y2];
+let i = vec![y1; y2].into_boxed_slice();

@replace@
identifier find.i;
@@

-f.write_all(i).unwrap()
+f.write_all(&i).unwrap()
