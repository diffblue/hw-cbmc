// foreach over associative arrays and nested dynamically sized arrays
// (1800-2017 12.7.3).  The loop variable of an associative dimension has
// the index type; the traversal is in the order of the keys (7.8, 7.9.4).

module main;

  typedef enum {RED, GREEN, BLUE} color_t;

  int           by_name[string];
  string        by_int[int];
  int           by_byte[byte unsigned];
  int           by_enum[color_t];
  int           none[string];
  int           nested[string][int], inner[int];
  int           queues[string][$];
  int           fixed_assoc[2][string];
  int           dyn_dyn[][];
  bit [3:0]     packed_elem[int];
  int           fixed[1:0][2:3];

  class C;
    static int s[string];
    int        p[int];
    function int total();
      total = 0;
      foreach (p[i]) total += i * p[i];
    endfunction
  endclass

  function automatic int count();
    int l[string];
    count = 0;
    l["x"] = 1; l["y"] = 2;
    foreach (l[k]) count += l[k];
  endfunction

  C c;
  int n;

  initial begin
    by_name["b"] = 2; by_name["c"] = 3; by_name["a"] = 1;
    foreach (by_name[k]) $display("name %s=%0d", k, by_name[k]);

    by_int[10] = "ten"; by_int[-3] = "minus"; by_int[2] = "two";
    foreach (by_int[i]) $display("int %0d=%s", i, by_int[i]);

    by_byte[200] = 1; by_byte[7] = 2;
    foreach (by_byte[i]) $display("byte %0d bits=%0d", i, $bits(i));

    by_enum[BLUE] = 1; by_enum[RED] = 2;
    foreach (by_enum[e]) $display("enum %s=%0d", e.name(), by_enum[e]);

    foreach (none[k]) $display("FAIL none %s", k);

    inner[5] = 50; inner[4] = 40; nested["p"] = inner;
    inner.delete(); inner[9] = 90; nested["o"] = inner;
    foreach (nested[k, i]) $display("nested %s %0d=%0d", k, i, nested[k][i]);
    foreach (nested[k]) $display("outer %s %0d", k, nested[k].num());

    queues["u"] = '{1, 2}; queues["v"] = {}; queues["w"] = '{3};
    foreach (queues[k, i]) $display("queue %s %0d=%0d", k, i, queues[k][i]);

    fixed_assoc[1]["z"] = 7;
    foreach (fixed_assoc[i, k]) $display("fixed_assoc %0d %s", i, k);

    dyn_dyn = new[2]; dyn_dyn[0] = new[1]; dyn_dyn[1] = new[2];
    foreach (dyn_dyn[i, j]) $display("dyn %0d %0d", i, j);

    packed_elem[6] = 4'b0110;
    foreach (packed_elem[i, b]) $display("packed %0d %0d=%b", i, b, packed_elem[i][b]);

    foreach (fixed[i, j]) $display("fixed %0d %0d", i, j);
    foreach (fixed[, j]) $display("skipped %0d", j);

    C::s["q"] = 1;
    foreach (C::s[k]) $display("static %s", k);
    c = new; c.p[3] = 2; c.p[4] = 5;
    foreach (c.p[i]) $display("property %0d", i);
    $display("total=%0d count=%0d", c.total(), count());

    // break and continue
    foreach (by_name[k]) begin
      if (k == "a") continue;
      $display("first %s", k);
      break;
    end

    // entries may be deleted in the loop
    foreach (by_name[k]) by_name.delete(k);
    $display("left %0d", by_name.num());
  end

endmodule
