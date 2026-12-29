// Covergroups: the examples of coverpoints of 19.3 and 19.5, the
// formal arguments of a covergroup (19.3), constants of the enclosing
// class in the expressions of bins (19.5), and binsof on transition bins
// (19.6.1.1).
module top;
  bit clk, reset;
  enum { red, green, blue } color;
  bit [3:0] pixel_adr, pixel_offset, pixel_hue;
  bit [1:0] s0;
  int vx, vy;

  // 19.3: two coverpoints and two crosses; coverpoints are implicitly
  // declared for color and pixel_adr (once: color is in both crosses).
  covergroup g2 @(posedge clk);
    Hue: coverpoint pixel_hue;
    Offset: coverpoint pixel_offset;
    AxC: cross color, pixel_adr;      // cross 2 variables (implicitly declared
                                      // coverpoints)
    all: cross color, Hue, Offset;    // cross 1 variable and 2 coverpoints
  endgroup

  // 19.5: the names of the coverpoints; an implicit coverpoint y for the
  // cross.
  covergroup cg ( ref int x , ref int y, input int c);
    coverpoint x;                     // creates coverpoint "x" covering the formal "x"
    b: coverpoint y;                  // creates coverpoint "b" covering the formal "y"
    cx: coverpoint x;                 // creates coverpoint "cx" covering the formal "x"
    option.weight = c;                // set weight of "cg" to value of formal "c"
    bit [7:0] d: coverpoint y[31:24]; // creates coverpoint "d" covering the
                                      // high order 8 bits of the formal "y"
    e: coverpoint x {
      option.weight = 2;              // set the weight of coverpoint "e"
    }
    cross x, y {                      // Creates implicit coverpoint "y" covering
                                      // the formal "y". Then creates a cross of
                                      // coverpoints "x", "y"
      option.weight = c;              // set weight of cross to value of formal "c"
    }
  endgroup

  // 19.5: s0 is covered only if reset is false
  covergroup g4;
    coverpoint s0 iff(!reset);
  endgroup

  // 19.3: an input argument has the value passed to new; a ref argument
  // is the variable that is sampled; a default value of an argument
  covergroup ga (ref int v, input int lim, int top = 9);
    coverpoint v { bins lo = {[0:lim]}; bins hi = {[lim+1:top]}; }
  endgroup

  // 19.5: constants of the enclosing class in the expressions of bins;
  // the instance constant is initialized before the covergroup is
  // constructed
  class C;
    bit [3:0] m;
    const int k;
    static const int MAX = 12;
    covergroup cov;
      coverpoint m { bins lo = {[0:k]}; bins top = {[MAX:$]}; }
    endgroup
    function new(int n);
      k = n;
      cov = new;
    endfunction
  endclass

  // 19.6.1.1: binsof uses the last value of the transition
  covergroup gt with function sample();
    ct : coverpoint s0 { bins up = (0 => 1), (1 => 2); bins down = (3 => 0); }
    cr : coverpoint reset;
    x : cross ct, cr { bins to0 = binsof(ct) intersect {0}; }
  endgroup

  g2 c2 = new;
  int lim = 3;
  cg c1 = new(vx, vy, 3);
  g4 c4 = new;
  ga a1 = new(vx, lim);
  // 19.3: a ref argument is treated as a const ref argument, so that a
  // const variable can be passed
  const int kc = 6;
  ga a2 = new(kc, 5);
  C o = new(2);
  gt t = new;
  int covered, total;
  real r;

  initial begin
    r = c2.get_inst_coverage(covered, total);
    // Hue 16, Offset 16, color 3, pixel_adr 16, AxC 48, all 768
    $display("g2: %0d bins", total);
    r = c1.get_inst_coverage(covered, total);
    // x 64, b 64, cx 64, d 64 (of 256 values), e 64, y 64, the cross 4096
    $display("cg: %0d bins, weights %0d %0d %0d", total, c1.option.weight, c1.e.option.weight,
             c1.cx.option.weight);
    lim = 7;                          // no effect on a1: lo = {0..3}
    vx = 5; vy = 32'h0300_0000;
    c1.sample(); a1.sample();
    r = c1.d.get_inst_coverage(covered, total);
    $display("d: %0d/%0d", covered, total);           // y[31:24] = 3: 1/64
    r = a1.get_inst_coverage(covered, total);
    $display("ga: %0.0f", r);                         // 5 is in hi: 50
    a2.sample();
    $display("ga const: %0.0f", a2.get_inst_coverage());  // 6 is in hi = {6..9}: 50
    s0 = 1; reset = 1; c4.sample();
    $display("g4: %0.0f", c4.get_inst_coverage());    // 0
    reset = 0; c4.sample();
    $display("g4: %0.0f", c4.get_inst_coverage());    // 25
    o.m = 2; o.cov.sample(); o.m = 13; o.cov.sample();
    $display("C: %0.0f", o.cov.get_inst_coverage());  // lo = {0..2}, top = {12..15}: 100
    // to0 has the cross products of 'down' (its last value is 0): 2;
    // the automatic bins are those of 'up': 2
    r = t.x.get_inst_coverage(covered, total);
    $display("gt.x: %0d/%0d", covered, total);        // 0/3
    s0 = 3; t.sample(); s0 = 0; t.sample();           // 3 => 0: down, to0
    r = t.x.get_inst_coverage(covered, total);
    $display("gt.x: %0d/%0d", covered, total);        // 1/3
  end
endmodule
