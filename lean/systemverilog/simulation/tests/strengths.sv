// Strengths and their combination (28.11-28.12, 10.3.4, 21.2.1.4): the
// examples of 28.12.1 to 28.12.3 and the strength format %v.
module top;
  logic a, b, c, d, g, e;
  wire w1, w2, w3, w4, w5, w6, w7, w8, w9, wu, wl, w10, pd, ws, wu2, ws2, pd2, wl2;
  // Figure 28-3: pull1 and strong0 give strong0
  assign (pull1, pull0) w1 = 1;
  assign (strong1, strong0) w1 = 0;
  // Figure 28-4: weak1 and weak0 give a weak x
  assign (weak1, weak0) w2 = 1;
  assign (weak0, weak1) w2 = 0;
  // Figure 28-9: StH (bufif1 with an x control) and WeL give 36X
  bufif1 (w3, a, g);
  bufif0 (weak0, weak1) (w3, d, g);
  // Figure 28-16: StH from N1 and We0 from N2 give 36X
  and (strong1, highz0) N1 (w4, a, b);
  and (strong1, weak0) N2 (w4, c, d);
  // 28.10: pullup and pulldown, pull strength by default
  pullup (w5);
  pulldown (strong0) (w6);
  pullup (supply0, weak1) (w9);
  // 28.3.2: an open-collector nor
  nor (highz1, strong0) n1 (w7, a, d);
  // 28.12.3: an unambiguous signal and an ambiguous one
  assign (weak1, weak0) w8 = e;
  bufif1 (pull1, pull0) (w8, a, g);
  // Figure 28-11: the upper configuration gives 651, the lower one 530,
  // together 56X; with supply0 instead of the pulldown, StX (Figure 28-15)
  pullup (wu);
  nmos (wu, a, g);
  pulldown (pd);
  pmos (wl, pd, g);
  and (strong1, weak0) (wl, d, d);
  pullup (w10);
  nmos (w10, a, g);
  pulldown (pd2);
  pmos (wl2, pd2, g);
  and (strong1, weak0) (wl2, d, d);
  tran (w10, wl2);
  supply0 gnd;
  pmos (ws, gnd, g);
  and (strong1, weak0) (ws, d, d);
  tran (wu2, ws2);
  pullup (wu2);
  nmos (wu2, a, g);
  tran (ws, ws2);
  initial begin
    a = 1; b = 1'bx; c = 0; d = 0; g = 1'bx; e = 0;
    #1 $display("%v %v %v %v %v %v %v %v %v", w1, w2, w3, w4, w5, w6, w9, w7, w8);
    $display("%b %b %b %b %b %b %b %b %b", w1, w2, w3, w4, w5, w6, w9, w7, w8);
    $display("%v %v %v %b%b%b %v", wu, wl, w10, wu, wl, w10, ws2);
    a = 0; e = 1;
    #1 $display("%v %v %v %v %v %v %v %v %v", w1, w2, w3, w4, w5, w6, w9, w7, w8);
    g = 1;
    #1 $display("%v %v %v %v", w3, w8, w10, ws2);
    // strengths of variables and of expressions
    $display("%v %v %v %v %v", a, g, 1'bx, 1'bz, {a, g});
  end
endmodule
