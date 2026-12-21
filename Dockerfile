# Release container for the standalone CLI. Build with:
#   docker build -t architecture-check .
FROM ubuntu:24.04 AS build

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
    bash ca-certificates curl git python3 \
    && rm -rf /var/lib/apt/lists/*

# Pinned elan installer + checksum.
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/58e8d545e33641f66dbcbd22c4283109e71757be/elan-init.sh -o /tmp/elan-init.sh \
    && echo "4bacca9502cb89736fe63d2685abc2947cfbf34dc87673504f1bb4c43eda9264  /tmp/elan-init.sh" | sha256sum -c - \
    && sh /tmp/elan-init.sh -y --no-modify-path

ENV PATH="/root/.elan/bin:${PATH}"
WORKDIR /src
COPY architecture-lean ./architecture-lean
RUN cd architecture-lean && lake build architecture-check

FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates \
    && rm -rf /var/lib/apt/lists/*
COPY --from=build /src/architecture-lean/.lake/build/bin/architecture-check /usr/local/bin/architecture-check
ENTRYPOINT ["architecture-check"]
