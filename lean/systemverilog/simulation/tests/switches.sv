// MOS switches (28.7, Table 28-6), CMOS switches (28.9), bidirectional
// pass switches (28.8), and the strength reduction of 28.13 and 28.14.
module top;
  logic d, c, nc, pc;
  logic [3:0] vals;
  wire yn, yp, yrn, yrp, yc, yrc;
  nmos (yn, d, c);
  pmos (yp, d, c);
  rnmos (yrn, d, c);
  rpmos (yrp, d, c);
  cmos (yc, d, nc, pc);
  rcmos (yrc, d, nc, pc);
  // strength reduction of each strength through nmos and rnmos
  supply1 vdd;
  wire s7, s6, s5, s3, l4, m2, sm1, r7, r6, r5, r3, rl4, rm2, rs1;
  wire st, pu, we;
  assign st = 1;
  assign (pull1, pull0) pu = 1;
  assign (weak1, weak0) we = 1;
  trireg (large) cl; trireg cm; trireg (small) cs;
  nmos (s7, vdd, 1'b1);  rnmos (r7, vdd, 1'b1);
  nmos (s6, st, 1'b1);   rnmos (r6, st, 1'b1);
  nmos (s5, pu, 1'b1);   rnmos (r5, pu, 1'b1);
  nmos (s3, we, 1'b1);   rnmos (r3, we, 1'b1);
  logic chg;
  nmos (cl, vdd, chg); nmos (cm, vdd, chg); nmos (cs, vdd, chg);
  rtran (cl, rl4); rtran (cm, rm2); rtran (cs, rs1);
  tran (cl, l4); tran (cm, m2); tran (cs, sm1);
  // bidirectional switches: a bus segment driven from either side
  logic ea, eb, va, vb, en;
  wire ba, bb, bc, rb;
  bufif1 (ba, va, ea);
  bufif1 (bb, vb, eb);
  tranif1 (ba, bb, en);
  tranif0 (bb, bc, en);
  rtranif1 (bb, rb, en);
  initial begin
    vals = 4'b01xz;
    $display("d c : nmos pmos rnmos rpmos");
    for (int i = 3; i >= 0; i--)
      for (int j = 3; j >= 0; j--) begin
        d = vals[i]; c = vals[j];
        #1 $display("%b %b : %v %v %v %v", d, c, yn, yp, yrn, yrp);
      end
    $display("d n p : cmos rcmos");
    for (int i = 3; i >= 1; i--)
      for (int j = 3; j >= 0; j--)
        for (int k = 3; k >= 0; k--) begin
          d = vals[i]; nc = vals[j]; pc = vals[k];
          #1 $display("%b %b %b : %v %v", d, nc, pc, yc, yrc);
        end
    chg = 1;
    #1 chg = 0;
    #1 $display("nmos: %v %v %v %v  rnmos: %v %v %v %v", s7, s6, s5, s3, r7, r6, r5, r3);
    $display("tran: %v %v %v  rtran: %v %v %v", l4, m2, sm1, rl4, rm2, rs1);
    ea = 1; va = 0; eb = 0; vb = 1; en = 1;
    #1 $display("en=%b: %v %v %v %v", en, ba, bb, bc, rb);
    ea = 1; va = 0; eb = 1; vb = 1;
    #1 $display("en=%b: %v %v %v %v", en, ba, bb, bc, rb);
    en = 0;
    #1 $display("en=%b: %v %v %v %v", en, ba, bb, bc, rb);
    en = 1'bx; eb = 0;
    #1 $display("en=%b: %v %v %v %v", en, ba, bb, bc, rb);
  end
endmodule
