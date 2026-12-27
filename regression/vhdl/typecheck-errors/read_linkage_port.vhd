-- IEEE 1076-2008 6.5.2: "the value of a linkage port may be read or
-- updated only by appearing as an actual corresponding to an interface
-- object of mode linkage"; likewise 1076-1993 4.3.2.
entity read_linkage_port is
  port(a : linkage bit; c : out bit);
end;
architecture rtl of read_linkage_port is
begin
  c <= a; -- illegal: a is a linkage port
end;
