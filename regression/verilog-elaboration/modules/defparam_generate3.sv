module sub;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module main;

  // A defparam in a generate block sets the parameters of the instances in
  // and below that block (1800-2017 23.10.1).
  for(genvar i = 0; i < 2; i++) begin : outer
    localparam K = i * 10;

    // the instances are declared after the defparam
    defparam inner[0].instance1.P = K + 1;
    defparam outer[i].inner[1].instance1.P = K + 2;

    for(genvar j = 0; j < 2; j++) begin : inner
      sub instance1();
      sub #(.P(1)) instance2();
      defparam instance2.P = K + j + 3; // has priority
    end
  end

  p0: assert final (outer[0].inner[0].instance1.value == 1);
  p1: assert final (outer[0].inner[1].instance1.value == 2);
  p2: assert final (outer[1].inner[0].instance1.value == 11);
  p3: assert final (outer[1].inner[1].instance1.value == 12);
  p4: assert final (outer[0].inner[0].instance2.value == 3);
  p5: assert final (outer[1].inner[1].instance2.value == 14);

  // the instance in the generate block hides the one in the module
  sub instance3();

  case(2)
    1: begin : one
      sub instance3();
      defparam instance3.P = 1;
    end
    2: begin
      sub instance3();
      defparam instance3.P = 2;
    end
  endcase

  p6: assert final (genblk2.instance3.value == 2);
  p7: assert final (instance3.value == 0);

  // the branch that is not taken has no effect
  if(0) begin : not_taken
    defparam instance3.P = 3;
  end

  // a generate region is not a scope (1800-2017 27.3)
  sub instance4();

  generate
    defparam instance4.P = 4;
  endgenerate

  p8: assert final (instance4.value == 4);

  // the last defparam has priority
  if(1) begin : last
    sub instance5();
    defparam instance5.P = 5;
    defparam instance5.P = 6;
  end

  p9: assert final (last.instance5.value == 6);

  p10: assert final (outer[0].inner[0].instance2.value == 1);

endmodule
