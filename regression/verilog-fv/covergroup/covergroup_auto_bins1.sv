module main(input clk, input go);

  typedef enum logic [1:0] {IDLE, BUSY, DONE, ERROR} state_t;
  state_t state = IDLE;

  // ERROR is not reachable
  always_ff @(posedge clk)
    case(state)
      IDLE: if(go) state <= BUSY;
      BUSY: state <= DONE;
      default: state <= IDLE;
    endcase

  // 1800-2017 19.5.3: without bins, there is a bin for each named value
  // of the enum. The name of the coverpoint is that of the variable (19.5).
  covergroup cg @(posedge clk);
    coverpoint state;
  endgroup

  cg c = new;

endmodule
