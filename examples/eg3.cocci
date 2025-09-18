@r@
expression e, fname;
expression_list es1;
@@

fname!(e, es1);

@script:python r2@
assimilated;
e << r.e;
x << r.es1;
@@
global to_eprintln

parts = [e]
parts += x

if len(x) == 0:
	include_match=False
else:
	try:
		assimilated = to_eprintln(parts, unchanged=None)
		if assimilated == None:
			include_match=False
	except Exception as e:
		print("EXCEPTION:", e)
		include_match=False

@r3@
expression r2.assimilated;
expression r.e, r.es1, r.fname;
@@

-fname!(e, es1)
+fname!(assimilated)
