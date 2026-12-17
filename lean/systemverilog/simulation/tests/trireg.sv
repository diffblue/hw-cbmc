// trireg nets (6.6.4, 28.15.2, 28.16.2): the driven and the capacitive
// state (Figure 6-1), charge sharing in capacitive networks (Figures 6-2
// and 6-3), and charge decay (the example of 28.16.2.2).
module fig6_1;
  reg a, b;
  wire c, w;
  trireg d;
  assign w = 1;
  nmos nmos1 (c, w, a);
  nmos nmos2 (d, c, b);
  initial begin
    #1 $display("6-1: %0t initial: d=%v", $time, d);
    a = 1; b = 1;
    #1 $display("6-1: %0t a=%b b=%b c=%v d=%v", $time, a, b, c, d);
    #9 a = 0;
    #1 $display("6-1: %0t a=%b b=%b c=%v d=%v", $time, a, b, c, d);
  end
endmodule

module fig6_2;
  reg a, b, c, d;
  trireg (large) la;
  trireg (small) sm;
  trireg me1, me2;
  nmos n1 (la, c, a);
  nmos n2 (me1, d, a);
  tranif1 t1 (la, sm, b);
  tranif1 t2 (me1, me2, b);
  task show;
    #1 $display("6-2: %0t a=%b b=%b c=%b d=%b la=%v sm=%v me1=%v me2=%v", $time, a, b, c, d, la, sm, me1, me2);
  endtask
  initial begin
    #100;
    a = 1; b = 1; c = 1; d = 1; show;
    #9 b = 0; show;
    #9 c = 0; show;
    #9 d = 0; show;
    #9 a = 0; show;
    #9 b = 1; show;
  end
endmodule

module fig6_3;
  reg a, b, c;
  trireg (large) la;
  trireg (small) sm;
  wire x;
  assign x = a;
  tranif1 t1 (x, la, b);
  tranif1 t2 (la, sm, c);
  initial begin
    #200;
    a = 1; b = 1; c = 1;
    #1 $display("6-3: %0t la=%v sm=%v", $time, la, sm);
    #9 b = 0;
    #1 $display("6-3: %0t la=%v sm=%v", $time, la, sm);
    #9 c = 0;
    #1 $display("6-3: %0t la=%v sm=%v", $time, la, sm);
    #9 c = 1;
    #1 $display("6-3: %0t la=%v sm=%v", $time, la, sm);
  end
endmodule

module capacitor;
  logic data, gate;
  // trireg declaration with a charge decay time of 50 time units
  trireg (large) #(0,0,50) cap1;
  nmos nmos1 (cap1, data, gate);
  initial begin
    #300;
    $monitor("decay: %0d data=%v gate=%v cap1=%v", $time, data, gate, cap1);
    data = 1;
    // toggle the driver of the control input to the nmos switch
    gate = 1;
    #10 gate = 0;
    #30 gate = 1;
    #10 gate = 0;
    #100 $finish;
  end
endmodule
