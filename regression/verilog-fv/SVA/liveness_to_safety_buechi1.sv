module main(input clk, input req, input en);

  reg ack, ack_en, done;

  initial ack = 0;
  initial ack_en = 0;
  initial done = 0;

  always @(posedge clk) begin
    ack <= req;
    ack_en <= req && en;
    done <= ack;
  end

  // expected to pass
  p0: assert property (req |=> s_eventually ack);

  // expected to fail: en may stay 0
  p1: assert property (req |=> s_eventually ack_en);

  // The Buechi automata for these have both a liveness
  // and a safety component.
  // expected to pass
  p2: assert property (req |=> (ack and s_eventually done));

  // expected to fail
  p3: assert property (req |=> (ack_en and s_eventually done));

endmodule
