module main(input clk, input go);

  typedef enum logic [1:0] {IDLE, BUSY, DONE} state_t;
  state_t state = IDLE;

  // BUSY lasts for one cycle
  always_ff @(posedge clk)
    case(state)
      IDLE: if(go) state <= BUSY;
      BUSY: state <= DONE;
      default: state <= IDLE;
    endcase

  // 1800-2017 19.5.2: bins for transitions, over successive samples
  covergroup cg @(posedge clk);
    cp: coverpoint state {
      bins start = (IDLE => BUSY);                  // covered
      bins full = (IDLE => BUSY => DONE => IDLE);   // covered
      bins skip = (IDLE => DONE);                   // cannot be covered
      bins wait3 = (IDLE [*3]);                     // covered
      bins busy2 = (BUSY [*2]);                     // cannot be covered
      // from_idle[0=>0], from_idle[0=>1] covered, from_idle[0=>2] not
      bins from_idle[] = (IDLE => IDLE, BUSY, DONE);
    }
  endgroup

  cg c = new;

endmodule
