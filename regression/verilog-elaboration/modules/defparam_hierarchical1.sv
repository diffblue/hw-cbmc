module leaf;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module mid;
  leaf l1();
  leaf l2();
  leaf l3();

  // earlier in the source text than the one in main
  defparam l2.P = 21;
endmodule

module top_mid;
  mid m();
endmodule

module main;

  // A defparam for an instance below an instance (1800-2017 23.10.1).
  mid m1();
  mid a[1:0]();
  top_mid t();

  if(1) begin : block
    mid m2();
    defparam m2.l1.P = 3;
  end

  defparam m1.l1.P = 1;
  defparam m1.l2.P = 2; // the last one in the source text
  defparam a[1].l1.P = 4;
  defparam t.m.l3.P = 5;

  p0: assert final (m1.l1.value == 1);
  p1: assert final (m1.l2.value == 2);
  p2: assert final (block.m2.l1.value == 3);
  p3: assert final (a[1].l1.value == 4);
  p4: assert final (a[0].l1.value == 0);
  p5: assert final (t.m.l3.value == 5);
  p6: assert final (a[0].l2.value == 21);
  p7: assert final (m1.l3.value == 0);
  p8: assert final (m1.l1.value == 0);

endmodule
