-- IEEE 1076-1993 4.3.2: a port of mode out may not be read; this
-- includes the signal attributes 'event etc. (Legal in 1076-2008 6.5.2.)
entity read_out_port_event is
  port(a : in bit; b : out bit; c : out bit);
end;
architecture rtl of read_out_port_event is
begin
  b <= a;
  process(a)
  begin
    if b'event then -- illegal: b is an out port
      c <= '1';
    end if;
  end process;
end;
