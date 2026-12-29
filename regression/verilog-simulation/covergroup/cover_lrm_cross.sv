// Covergroups: the examples of crosses of 19.6, 19.6.1 and 19.6.1.1.
module top;
  bit [3:0] a, b, c;
  bit [31:0] a_var;
  bit [3:0] b_var;
  int i, j;
  bit [7:0] v_a, v_b;

  // 19.6: implicit coverpoints a and b with 16 bins auto[0] ... auto[15]
  // each; aXb has 256 cross products.
  covergroup cov with function sample();
    aXb : cross a, b;
  endgroup

  // 19.6: the same number of cross products with the coverpoint BC.
  covergroup cov2 with function sample();
    BC: coverpoint b+c;
    aXb : cross a, BC;
  endgroup

  // 19.6: 16 x 10 = 160 cross product bins <auto[0],yy[0]> ...
  // <auto[15],yy[9]>.
  covergroup cov3 with function sample();
    A: coverpoint a_var { bins yy[] = { [0:9] }; }
    CC: cross b_var, A;
  endgroup

  // 19.6.1: x1 has <i[0],j[0]>, <i[0],j[1]>, <i[1],j[0]>, <i[1],j[1]>;
  // x2 has i_zero (for <i[0],j[0]> and <i[0],j[1]>) and the automatic
  // bins <i[1],j[0]> and <i[1],j[1]>, which are retained.
  covergroup ct with function sample();
    coverpoint i { bins i[] = { [0:1] }; }
    coverpoint j { bins j[] = { [0:1] }; }
    x1: cross i,j;
    x2: cross i,j {
      bins i_zero = binsof(i) intersect { 0 };
    }
  endgroup

  // 19.6.1.1: c1 has 4 cross products (<a1,b1> ... <a1,b4>), c2 has 7
  // (<a2,b1>, <a2,b2>, <a2,b3>, <a2,b4>, <a1,b2>, <a3,b2>, <a4,b2>), c3
  // has 1 (<a1,b4>); 6 automatic bins are retained: <a3,b1>, <a4,b1>,
  // <a3,b3>, <a4,b3>, <a3,b4>, <a4,b4>.  The cross has 3 + 6 = 9 bins.
  covergroup cg with function sample();
    a: coverpoint v_a
    {
      bins a1 = { [0:63] };
      bins a2 = { [64:127] };
      bins a3 = { [128:191] };
      bins a4 = { [192:255] };
    }
    b: coverpoint v_b
    {
      bins b1 = {0};
      bins b2 = { [1:84] };
      bins b3 = { [85:169] };
      bins b4 = { [170:255] };
    }
    c : cross a, b
    {
      // the report lists the automatic bins that are not covered
      option.cross_num_print_missing = 6;
      bins c1 = ! binsof(a) intersect {[100:200]};// 4 cross products
      bins c2 = binsof(a.a2) || binsof(b.b2);// 7 cross products
      bins c3 = binsof(a.a1) && binsof(b.b4);// 1 cross product
    }
  endgroup

  cov g = new;
  cov2 g2 = new;
  cov3 g3 = new;
  ct t = new;
  cg x = new;
  int covered, total;
  real r;

  initial begin
    r = g.aXb.get_inst_coverage(covered, total);  $display("cov.aXb: %0d", total);    // 256
    r = g2.aXb.get_inst_coverage(covered, total); $display("cov2.aXb: %0d", total);   // 256
    r = g3.CC.get_inst_coverage(covered, total);  $display("cov3.CC: %0d", total);    // 160
    r = x.c.get_inst_coverage(covered, total);    $display("cg.c: %0d", total);       // 9
    a = 1; b = 2; g.sample();                     // <auto[1],auto[2]>
    b_var = 15; a_var = 9; g3.sample();           // <auto[15],yy[9]>
    b_var = 0; a_var = 10; g3.sample();           // a_var is in no bin: no cross product
    i = 0; j = 1; t.sample();                     // x1 <i[0],j[1]>; x2 i_zero
    i = 1; j = 1; t.sample();                     // <i[1],j[1]> in both
    i = 2; j = 0; t.sample();                     // i is in no bin
    v_a = 10; v_b = 200; x.sample();              // <a1,b4>: c1 and c3
    v_a = 10; v_b = 5; x.sample();                // <a1,b2>: c1 and c2
    v_a = 130; v_b = 0; x.sample();               // <a3,b1>: an automatic bin
    v_a = 250; v_b = 50; x.sample();              // <a4,b2>: c2
    r = x.c.get_inst_coverage(covered, total);
    $display("cg.c: %0.2f %0d/%0d", r, covered, total);   // c1, c2, c3, <a3,b1>: 4/9
    // the report lists <a3,b1> with its hit, and the other five automatic
    // bins that 19.6.1.1 names as missing
  end
endmodule
